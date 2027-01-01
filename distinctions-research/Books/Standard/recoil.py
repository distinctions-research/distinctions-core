"""Finite local reset orders and exact linear symplectic checks."""
import numpy as np
J=np.kron(np.eye(3,dtype=int),[[0,1],[-1,0]])
def act(z,step):
    q,k,a,p,b,r=z
    if step=='write':return np.array([q,k-p,a+q,p,b,r])
    if step=='undo':return np.array([q,k+p,a-q,p,b,r])
    if step=='drain':return np.array([q,k,a+b,r,a,p-r])
    if step=='swap':return np.array([q,k,b,r,a,p])
    return np.array([q+step*a,k,a,p-step*k,b,r])
for step in ['write','undo','drain','swap',3]:
    M=np.array([act(e,step) for e in np.eye(6,dtype=int)]).T
    assert np.array_equal(M.T@J@M,J)
for step in ['drain','swap']:
    for s in [.01,.1,.3]:
        z=act(act([.7,.5,0,0,0,0],'write'),s)
        early=act(act(z,step),'undo')
        late=act(act(z,'undo'),step)
        assert np.allclose(early[:2],[.7*(1+s),.5])
        assert np.allclose(late[:2],[.7*(1+s),.5*(1-s)])
print('Five linear symplectic maps and six return comparisons passed.')
