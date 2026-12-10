module

public import SpectralRegularisation.Implementation.RootAssemblyQRPhysicalTraversalWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open scoped BigOperators

theorem qr_compute_price {n:ℕ} (positive:1≤n) (b i source:ℕ) (bits:1≤b) (rank:i<n)
    (read:source≤150+100*n+20*b):
    source+52000*(n+1)*(b+1)+70*n+30*i+552*b+457≤215000*n*b:=by
  have nb:n≤n*b:=Nat.le_mul_of_pos_right _ bits
  have bn:b≤n*b:=Nat.le_mul_of_pos_left _ positive
  nlinarith [Nat.zero_le (n*b)]

theorem quadratic_qr_price {n L:ℕ} (positive:1≤n) (posL:1≤L) (level:Fin n→ℕ) (desc:Antitone level)
    (mass:(∑ i,2^(level i))≤322*n*L) (cost:Fin n→ℕ)
    (read:∀ i,cost i≤150+100*n+20*2^(level i)):
    8*n^2+32*n+37+1+((∑ i,qrTraversalTariff level cost i)+1)≤80000000*n^2*L:=by
  have charge:=(total_maintenance_price positive level desc mass)
  have price:(∑ i,qrTraversalTariff level cost i)≤(215000*n)*(∑ i,2^(level i))+(∑ i,traversalMaintenance level i):=by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact Nat.add_le_add_right (qr_compute_price positive (2^(level i)) i.val (cost i) Nat.one_le_two_pow i.isLt (read i)) _
  have bound:=Nat.mul_le_mul_left (215000*n) mass
  have n2:n≤n^2:=by simpa [pow_two] using Nat.le_mul_of_pos_right n positive
  have l2:n^2≤n^2*L:=Nat.le_mul_of_pos_right _ posL
  have one:1≤n^2*L:=positive.trans (n2.trans l2)
  nlinarith only [price,charge,bound,n2,l2,one]
end NLARootMixedQR
end
