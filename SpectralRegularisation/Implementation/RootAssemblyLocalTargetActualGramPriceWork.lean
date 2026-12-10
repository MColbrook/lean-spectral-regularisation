module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAllGramRowsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetQuadraticPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open scoped BigOperators
theorem actual_gram_price (G cap T k:ℕ)(hasGroups:1≤G)(positive:1≤cap)(depth:T≤cap)(logarithm:Nat.clog 2 (k+1)≤cap):
    allGramFee G cap T k≤908*(G*cap+1)^2:=by
  let cost:=6*T+107+22*Nat.clog 2 (k+1)
  have fee:cost≤200*cap:=by dsimp [cost];omega
  have formula(i j:ℕ):gramPairFee G cap T k i j+2=
      localBlockSize G cap i*(37*localBlockSize G cap j+8)+3+cost:=by
    dsimp [gramPairFee,cost];omega
  have bound:=local_target_gram_price G cap cost hasGroups positive fee
  let inside:=fun i=>∑ j∈Finset.range (G+1),(localBlockSize G cap i*(37*localBlockSize G cap j+8)+3+cost)
  have charge:allGramFee G cap T k=(∑i∈Finset.range (G+1),inside i)+7*(G+1)+1:=by
    unfold allGramFee; simp_rw [formula]
    change (∑ i∈Finset.range (G+1),(inside i+5+2))+1=_
    simp only [Nat.add_assoc,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
    ring
  have g:G≤G*cap:=by simpa using (Nat.mul_le_mul_left G positive)
  have up:G+1≤(G*cap+1)^2:=by
    have u:=Nat.le_mul_of_pos_right (G*cap+1) (show 0<G*cap+1 by omega)
    rw [pow_two];omega
  rw [charge]
  change (∑i∈Finset.range (G+1),inside i)≤900*(G*cap+1)^2 at bound
  omega
end NLARootBatch.LocalTarget
end

