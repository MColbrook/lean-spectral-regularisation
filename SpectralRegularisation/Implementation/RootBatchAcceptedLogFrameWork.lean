module

public import SpectralRegularisation.Implementation.RootBatchPhysicalPhaseAppendWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log
open DeterministicSpectralRegularisation
/-- Addresses in the retained prefix which lie outside the single newly committed record. -/
def LogOutside (n slot top:ℕ)(a f:MachineState):Prop:=
  ∀ x,x<top → x<slot ∨ slot+6*n+2≤x → f.memory x=a.memory x
theorem LogOutside.before {n slot low high:ℕ} {a b f:MachineState}
    (fr:LogOutside n slot high b f)(lim:low≤high)(old:∀ x,x<low → b.memory x=a.memory x):
    LogOutside n slot low a f:=fun x hx hx'=> (fr x (hx.trans_le lim) hx').trans (old x hx)
theorem LogOutside.after {n slot top:ℕ} {a f g:MachineState}
    (fr:LogOutside n slot top a f)(old:∀ x,x<top → g.memory x=f.memory x):
    LogOutside n slot top a g:=fun x hx hx'=> (old x hx).trans (fr x hx hx')
end NLARootBatch.Log
end
