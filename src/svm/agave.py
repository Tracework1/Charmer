# Runs Solana transactions in the real VM, for Charmer to compare itself with. LiteSVM is the Agave
# runtime in a library, and solders carries it: pip install solders
# One JSON command per line in, one JSON answer per line out. No key is ever held: signatures are not
# checked here, so a signer is only a name.
import sys, json, base64
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.account import Account
from solders.instruction import Instruction, AccountMeta
from solders.message import Message
from solders.transaction import Transaction
from solders.signature import Signature
PAYER = Pubkey.from_bytes(bytes([0xfe] * 31 + [1]))
b = base64.b64decode
e = lambda x: base64.b64encode(bytes(x)).decode()
def fresh():
    s = LiteSVM().with_sigverify(False).with_blockhash_check(False).with_transaction_history(0)
    s.airdrop(PAYER, 10 ** 13)
    return s
svm = fresh()
def acct(k):
    a = svm.get_account(Pubkey.from_bytes(b(k)))
    return None if a is None else {"lamports": str(a.lamports), "owner": e(a.owner), "data": e(a.data), "executable": a.executable}
for line in sys.stdin:
    c = json.loads(line); op = c["op"]
    try:
        if op == "reset": svm = fresh(); r = {"ok": True}
        elif op == "program": svm.add_program(Pubkey.from_bytes(b(c["id"])), b(c["elf"])); r = {"ok": True}
        elif op == "set": svm.set_account(Pubkey.from_bytes(b(c["key"])), Account(int(c["lamports"]), b(c["data"]), Pubkey.from_bytes(b(c["owner"])), c.get("executable", False))); r = {"ok": True}
        elif op == "slot": svm.warp_to_slot(int(c["slot"])); r = {"ok": True}
        elif op == "get": r = {"ok": True, "accounts": [acct(k) for k in c["keys"]]}
        elif op == "tx":
            ix = Instruction(Pubkey.from_bytes(b(c["id"])), b(c["data"]), [AccountMeta(Pubkey.from_bytes(b(m["key"])), m["signer"], m["writable"]) for m in c["metas"]])
            m = Message([ix], PAYER); t = Transaction.populate(m, [Signature.default()] * m.header.num_required_signatures)
            x = svm.send_transaction(t); bad = hasattr(x, "err"); meta = x.meta() if bad else x
            r = {"ok": True, "err": str(x.err()) if bad else None, "logs": list(meta.logs()), "cu": meta.compute_units_consumed()}
        else: r = {"ok": False, "why": "unknown op"}
    except BaseException as x: r = {"ok": False, "why": str(x)[:400]}
    sys.stdout.write(json.dumps(r) + "\n")
sys.stdout.flush()
