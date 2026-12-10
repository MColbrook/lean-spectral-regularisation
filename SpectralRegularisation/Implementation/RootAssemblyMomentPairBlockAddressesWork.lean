module

public import SpectralRegularisation.Implementation.RootBatchMomentColumnIndexWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation
def momentBetaState (a:MachineState)(beta:ℕ):MachineState:={a with indices:=Function.update a.indices 192405 beta}
def momentRowOffset (a:MachineState):ℕ:=(a.indices 190345*a.indices 192407+a.indices 190436)*a.indices 192408
def momentColOffset (a:MachineState):ℕ:=(a.indices 192400*a.indices 192407+a.indices 192401)*a.indices 192408
def momentBlockAddress (a:MachineState)(alpha beta:ℕ):ℕ:=momentColumnAddress (momentBetaState a beta) alpha
theorem moment_block_address (a:MachineState)(alpha beta:ℕ):
    momentBlockAddress a alpha beta=a.indices 192100+2*((momentRowOffset a+alpha)*a.indices 192101+(momentColOffset a+beta)):=by
  unfold momentBlockAddress
  rw [moment_column_address]
  simp [coarseMomentFeatureId,momentBetaState,momentRowOffset,momentColOffset,Function.update_apply]
theorem different_product_components {D row row' col col' left right:ℕ}(c:col<D)(c':col'<D)(diff:col≠col')
    (l:left<2)(r:right<2):2*(row*D+col)+left≠2*(row'*D+col')+right:=by
  intro equal
  have raw:row*D+col=row'*D+col':=by omega
  have m:=congrArg (·%D) raw
  have i:(row*D+col)%D=col:=by simp [Nat.add_mod,Nat.mod_eq_of_lt c]
  have j:(row'*D+col')%D=col':=by simp [Nat.add_mod,Nat.mod_eq_of_lt c']
  exact diff (i.symm.trans (m.trans j))
theorem moment_block_disjoint (a:MachineState){i j u v left right q:ℕ}
    (u0:u<q)(v0:v<q)(diff:u≠v)(height:momentColOffset a+q≤a.indices 192101)
    (l:left<2)(r:right<2):
    momentBlockAddress a i u+left≠momentBlockAddress a j v+right:=by
  rw [moment_block_address,moment_block_address]
  intro eq
  apply different_product_components (D:=a.indices 192101) (row:=momentRowOffset a+i) (row':=momentRowOffset a+j)
    (col:=momentColOffset a+u) (col':=momentColOffset a+v) (left:=left) (right:=right) (by omega) (by omega)
    (by omega) l r
  omega
theorem moment_block_live (a:MachineState){i beta q:ℕ}(ai:i<q)(bi:beta<q)(rows:momentRowOffset a+q≤a.indices 192101)
    (cols:momentColOffset a+q≤a.indices 192101)(arena:a.indices 192100+2*(a.indices 192101)^2≤a.indices 31):
    momentBlockAddress a i beta+2≤a.indices 31:=by
  have small:coarseMomentFeatureId (momentBetaState a beta)<a.indices 192101:=by
    simp [coarseMomentFeatureId,momentBetaState,Function.update_apply];unfold momentColOffset at cols;omega
  exact moment_column_address_live (momentBetaState a beta) q i ai (by simpa [momentBetaState,momentRowOffset,Function.update_apply] using rows)
    small arena
end NLARootBatch.MomentConstruction
end
