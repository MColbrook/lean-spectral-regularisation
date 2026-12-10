module

public import SpectralRegularisation.Implementation.FastL1TreeShapeWork
public import SpectralRegularisation.Implementation.FastL1TreeBoundaryDataWork

@[expose] public section

/-! Proof-only full-tree boundary model. Runtime never calls this recursive
function: the actual leaf loop and descending parent loop construct it. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeNodes
open NLAFastL1Record NLAFastL1TreeBoundaryData

def defaultRecord : Record:=mkRecord 0 0 0

def nodeRecord (P : ℕ) (xs : List Record) (i : ℕ) : Option Record :=
  if h : i<P-1 then
    preferRight (nodeRecord P xs (2*i+1)) (nodeRecord P xs (2*i+2))
  else if i-(P-1)<xs.length then some (xs.getD (i-(P-1)) defaultRecord) else none
termination_by 2*P-1-i
decreasing_by all_goals omega

theorem node_internal (P : ℕ) (xs : List Record) (i : ℕ) (h : i<P-1) :
    nodeRecord P xs i=preferRight (nodeRecord P xs (2*i+1)) (nodeRecord P xs (2*i+2)) := by
  rw [nodeRecord,dif_pos h]

theorem node_leaf (P : ℕ) (xs : List Record) (j : ℕ) (hj : j<xs.length) :
    nodeRecord P xs (P-1+j)=some (xs.getD j defaultRecord) := by
  rw [nodeRecord,dif_neg (by omega)]
  have hSub : P-1+j-(P-1)=j:=by omega
  rw [hSub,if_pos hj]

theorem node_padding (P : ℕ) (xs : List Record) (j : ℕ) (hj : xs.length ≤ j) :
    nodeRecord P xs (P-1+j)=none := by
  rw [nodeRecord,dif_neg (by omega)]
  have hSub : P-1+j-(P-1)=j:=by omega
  rw [hSub,if_neg (by omega)]

end NLAFastL1TreeNodes
end
