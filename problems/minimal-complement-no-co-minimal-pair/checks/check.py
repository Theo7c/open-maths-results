"""Window check of the explicit claims for C = 2N0 u {-1,-5,-9,...}. Not a proof.
Sums are tested on |z|<=R with sets truncated at |x|<=L=6R.
Part 1 (complement D, finite): z=c+d with d in {0,1,2,3} gives |c|<=R+3<L, so no
representation is lost, for odd or even z. Its witnesses are -1,-3 (odd) and -4,-2 (even).
Part 2 (W, the script's name for W0; max 1): a representation z=c+w lost because
w<-L has c>L-R, so c, w and z are all even. The Part 2 witnesses are odd, so their
representation lists are complete. For even z the test only shows that one exists."""
R=200; L=6*R
C={2*n for n in range(L//2+1)}|{-1-4*k for k in range(L//4)}
D={0,1,2,3}
W={0,1}|{-2-4*k for k in range(L//4)}
def reps(z,A,B): return [(z-b) for b in B if z-b in A]
for z in range(-R,R+1):
    assert reps(z,C,D), ("D",z)
    assert reps(z,C,W), ("W",z)
for d,z in {0:-1,1:-4,2:-3,3:-2}.items():
    assert [z-c for c in reps(z,C,D)]==[d]
for c in C:
    if abs(c)<R:
        z=c+1 if c%2==0 else c
        assert reps(z,C,W)==[c],(c,z)
# W is not minimal: {1,0,-2} plus any unbounded-below even tail suffices, e.g. drop -6
W2=W-{-6}
assert all(reps(z,C,W2) for z in range(-R,R+1))
print("all checks pass, R =",R)
