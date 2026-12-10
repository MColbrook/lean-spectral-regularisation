module

public import SpectralRegularisation.Implementation.RootBatchQRCallSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

theorem Resident.rebind {bits rows n cols bias : ℕ} {H : ℤ} {M M' : ℕ→ℕ→ℤ} {mem : ℕ→ℝ}
    (tab : Resident bits rows n H M cols bias mem) (agree : ∀ i,i<rows → ∀ j,j<n → M i j=M' i j) :
    Resident bits rows n H M' cols bias mem:=by
  constructor
  · intro j hj;rw [tab.columns j hj];change (∑ i∈Finset.range rows,_)=∑ i∈Finset.range rows,_
    apply Finset.sum_congr rfl;intro i hi;rw [agree i (Finset.mem_range.mp hi) j hj]
  · intro i hi;rw [tab.biases i hi]
    have sums : (∑ j∈Finset.range n,(M i j:ℝ))=∑ j∈Finset.range n,(M' i j:ℝ):=by
      apply Finset.sum_congr rfl;intro j hj;rw [agree i hi j (Finset.mem_range.mp hj)]
    change (H:ℝ)*(∑ j∈Finset.range n,(M i j:ℝ))+_= (H:ℝ)*(∑ j∈Finset.range n,(M' i j:ℝ))+_
    rw [sums]

theorem QRTableSource.rebind {a : MachineState} {adj : Bool} {N j b : ℕ} {left right : Bool→ℕ→ℕ→ℝ}
    (tab : QRTableSource a adj N j b left) (agree : ∀ p i,i<(if adj then j else N) → ∀ k,k<(if adj then N else j) → left p i k=right p i k) :
    QRTableSource a adj N j b right:=by
  refine ⟨tab.dim,tab.rank,tab.small,tab.positive,tab.budget,tab.bits,tab.mesh,tab.shift,tab.radix,tab.power,
    fun p i hi k hk=>(agree p i hi k hk) ▸ tab.entries p i hi k hk,tab.cols,tab.biases,?_⟩
  intro p;apply (tab.stored p).rebind
  intro i hi k hk;rw [agree p i hi k hk]
end NLARootBatch.Packed
end
