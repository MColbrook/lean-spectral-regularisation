module

public import SpectralRegularisation.Implementation.RootBatchReferenceGeometricRowLayoutWork
public import SpectralRegularisation.Implementation.RootBatchReferenceGeometricRowMassWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
open NLARootBatch.MomentConstruction DeterministicSpectralRegularisation
def ticketRowRate (k top q:ℕ):ℕ:=119+22*Nat.clog 2 (k+1)+11*Nat.clog 2 (top+1)+2*(q*q)*(111+22*Nat.clog 2 (k+1))+8*q
theorem geometric_row_tariff {n d r s p floor addr top h g:ℕ}{x:Fin (n-d)→ℂ}{U:Fin (n-d)→Fin r→ℂ}
    {R:ℕ→ℕ→ℂ}{mem:ℕ→ℝ}(i:Fin (n-d))(I:PublishedWindow p floor addr top x h i R mem)(depth:h≤g)
    (ranges:∀ j:Fin (n-d),FirstCellRank x g j→∃l u,LocatedRange x g (sortedRankCell x g j) l u)
    (ptr A D:ℕ)(m:ℕ→ℝ)(row:(g+1)*(n-d)*(r*s)≤D)(col:(h*(n-d)+i.val)*(r*s)+r*s≤D):
    let k:=n-d
    let q:=r*s
    let G:=(tailMatrix d n R)ᴴ*tailMatrix d n R
    let L:=geometricRowLayout x U G h g i I.rows I.uniqueR top ptr A D m ((2:ℝ)^p)⁻¹ row col
    (∑j∈Finset.range I.rows.length,(L.scene.fee j+2))+1≤I.rows.length*ticketRowRate k top q+1:=by
  classical
  intro k q G L
  let deg:=fun j:Fin I.rows.length=>occupiedDegree x g ((spatialPermutation x g).symm I.rows[j.val])
  let C:=q*q*(111+22*Nat.clog 2 (k+1))
  let P:=119+22*Nat.clog 2 (k+1)+11*Nat.clog 2 (top+1)+C+8*q
  have closed(y:Fin k)(inI:y∈I.rows)(j:Fin k)(same:sourceKey (cellWidth g) (x y)=sourceKey (cellWidth g) (x j)):j∈I.rows:=by
    apply (I.rowKeys j).mpr;rw [←ancestor_key depth same];exact (I.rowKeys y).mp inI
  have mass:(∑j:Fin I.rows.length,deg j)≤I.rows.length:=row_fine_mass x I.rows I.uniqueR closed ranges
  have term(j:Fin I.rows.length):L.scene.fee j.val+2≤C*deg j+P:=by
    change (if cap:j.val<I.rows.length then _ else 0)+2≤_
    rw [dif_pos j.isLt]
    change (if m (ptr+2*j.val)=0 then 35 else coarseMemberCost top k q (deg j))+5+2≤_
    split
    · dsimp only [P];omega
    · dsimp only [C,P,coarseMemberCost];ring_nf;omega
  apply Nat.add_le_add_right
  rw [←Fin.sum_univ_eq_sum_range]
  calc
    _≤∑j:Fin I.rows.length,(C*deg j+P):=Finset.sum_le_sum (fun j _=>term j)
    _=C*(∑j:Fin I.rows.length,deg j)+I.rows.length*P:=by simp [Finset.mul_sum,Finset.sum_add_distrib]
    _≤C*I.rows.length+I.rows.length*P:=Nat.add_le_add_right (Nat.mul_le_mul_left C mass) _
    _=I.rows.length*ticketRowRate k top q:=by unfold ticketRowRate;dsimp only [P,C];ring
end NLARootBatch.MomentGeometry
end
