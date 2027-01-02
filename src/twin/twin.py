# Runs the same transactions against two programs, each in its own real Solana VM (LiteSVM, the Agave
# runtime as a library), under the same address, and answers with what differed.
# One JSON command per line in, one answer per line out. No key is ever held: signatures are not checked.
import sys, json, base64, collections
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.account import Account
from solders.instruction import Instruction, AccountMeta
from solders.message import Message
from solders.transaction import Transaction
from solders.signature import Signature
b = base64.b64decode
e = lambda x: base64.b64encode(bytes(x)).decode()
PAYER = Pubkey.from_bytes(bytes([0xfe] * 31 + [1])); SIG = Signature.default(); ZERO = bytes(32)
vms = []; prog = None; keys = {}; first = {}; touched = collections.defaultdict(set); stored = []
def pk(s):
    k = keys.get(s)
    if k is None: k = keys[s] = Pubkey.from_bytes(b(s))
    return k
def fresh():
    return LiteSVM().with_sigverify(False).with_blockhash_check(False).with_transaction_history(0)
def state(s, k):
    a = s.get_account(k)
    return None if a is None or (a.lamports == 0 and len(a.data) == 0) else (a.lamports, bytes(a.owner), bytes(a.data))
show = lambda a: None if a is None else {"lamports": str(a[0]), "owner": e(a[1]), "data": e(a[2])}
def send(s, step):
    ix = Instruction(prog, b(step["data"]), [AccountMeta(pk(m[0]), bool(m[1]), bool(m[2])) for m in step["metas"]])
    m = Message([ix], PAYER); r = s.send_transaction(Transaction.populate(m, [SIG] * m.header.num_required_signatures))
    bad = hasattr(r, "err"); meta = r.meta() if bad else r; ret = meta.return_data()
    return (str(r.err()) if bad else None, bytes(ret.data) if ret is not None and not bad else b"", meta.compute_units_consumed(), meta)
def begin(c, on):
    # Nothing a past life wrote may leak into this one: every account it named goes back to what it was before any.
    here = {a["key"] for a in c["accounts"]} | {m[0] for st in c["steps"] for m in st["metas"]}
    for k in here:
        if k not in first: first[k] = vms[0].get_account(pk(k))
    for s in on:
        t = touched[id(s)]
        for k in t: s.set_account(pk(k), first[k] if first[k] is not None else Account(0, b"", Pubkey.default(), False))
        t.clear(); t.update(here); s.warp_to_slot(c.get("slot", 1000)); s.set_account(PAYER, Account(10 ** 12, b"", Pubkey.default(), False))
        for a in c["accounts"]: s.set_account(pk(a["key"]), Account(int(a["lamports"]), b(a["data"]), pk(a["owner"]), False))
    return sorted(here)
def solo(c, s):
    watch = begin(c, [s])
    for st in c["steps"]: r = send(s, st); yield r[0], r[1], [state(s, pk(k)) for k in watch]
def life(c):
    watch = begin(c, vms)
    out = []
    for n, st in enumerate(c["steps"]):
        x, y = (send(s, st) for s in vms); row = [x[0], y[0], x[2], y[2]]; why = None; detail = None
        if (x[0] is None) != (y[0] is None): why = "verdict"
        elif x[0] is not None:
            if x[0] != y[0]: why = "error"
        elif x[1] != y[1]: why = "answer"; detail = {"old": e(x[1]), "new": e(y[1])}
        if why in (None, "error"):
            for k in watch:
                p, q = state(vms[0], pk(k)), state(vms[1], pk(k))
                if p != q: why = "state"; detail = {"key": k, "old": show(p), "new": show(q)}; break
        row.append(why)
        if why: row.append({**(detail or {}), "logs": [list(x[3].logs())[-6:], list(y[3].logs())[-6:]]})
        out.append(row)
        if why and why != "error": break
    end = None
    if c.get("grow") and not (out and out[-1][4] and out[-1][4] != "error") and any(r[0] is None for r in out): end = [show(state(vms[0], pk(a["key"]))) for a in c["accounts"]]
    return out, end
for line in sys.stdin:
    c = json.loads(line)
    try:
        if c["op"] == "load":
            vms = [fresh(), fresh()]; prog = pk(c["id"]); why = []
            for s, k in zip(vms, ("old", "new")):
                try: s.add_program(prog, b(c[k])); why.append(None)
                except BaseException as x: why.append(str(x)[:300])
            r = {"ok": why == [None, None], "why": why}
        elif c["op"] == "life": rows, end = life(c); r = {"ok": True, "steps": rows, "end": end}
        elif c["op"] == "store": stored.append((c, [(x[0], x[1], x[2]) for x in solo(c, vms[0])])); r = {"ok": True}
        elif c["op"] == "hunt":
            # Another new program in the same place. Which of the stored lives is the first to tell it from the old one?
            try: vms[1] = fresh(); vms[1].add_program(prog, b(c["new"])); why = None
            except BaseException as x: why = str(x)[:200]
            hit = None; worded = None
            if why is None:
                for i, (l, was) in enumerate(stored):
                    for n, now in enumerate(solo(l, vms[1])):
                        a = was[n]
                        if (a[0] is None) != (now[0] is None) or a[1] != now[1] or a[2] != now[2]: hit = [i, n]; break
                        if a[0] != now[0] and worded is None: worded = [i, n]
                    if hit: break
            r = {"ok": True, "refused": why, "hit": hit, "worded": worded}
        else: r = {"ok": False, "why": "unknown op"}
    except BaseException as x: r = {"ok": False, "why": str(x)[:400]}
    sys.stdout.write(json.dumps(r) + "\n")
sys.stdout.flush()
