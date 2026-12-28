"""usage: run_shard.py F|H chart shard. Full proof = all shards of G (F) and GH (H), LEFT 0 each, plus run_schur.py, run_tail.py."""
from bnb import *; import bnb; from plan_boxes import *
kind,ch,k=sys.argv[1],sys.argv[2],int(sys.argv[3]); bnb.WS={'IIB':(.3,1,1)}
gr=(G if kind=='F' else GH)[ch]; g0,g1=gr[k],gr[k+1]
L=shard(pieces(ch) if kind=='F' else [tuple(b) for b in HP[ch]],g0,g1)
left=prove(ch,L,low if kind=='F' else low2,T=52)
print('RESULT',kind,ch,'gamma/third in [%r, %r]'%(float(g0),float(g1)),'LEFT',left)
