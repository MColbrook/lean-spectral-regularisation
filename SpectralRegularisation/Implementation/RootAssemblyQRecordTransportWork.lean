module

public import SpectralRegularisation.Implementation.RootAssemblyQStoredTailWork
public import SpectralRegularisation.Implementation.RootAssemblyQFinalBitsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.FinalQ
open DeterministicSpectralRegularisation NLARootBatch.Packed

theorem FinalQRecord.transport {n b addr cap cap' : ℕ} {mem mem' : ℕ→ℝ} {q : ℕ→ℕ} {Q : Bool→ℕ→ℕ→ℝ}
    (r:FinalQRecord n b addr cap mem q Q) (top:cap≤cap')
    (desc:∀ o,o<21 → mem' (addr+o)=mem (addr+o))
    (columns:∀ (p:Bool) j,j<n → mem' (q (if p then 4 else 3)+j)=mem (q (if p then 4 else 3)+j))
    (biases:∀ (p:Bool) i,i<n → mem' (q (if p then 6 else 5)+i)=mem (q (if p then 6 else 5)+i)) :
    FinalQRecord n b addr cap' mem' q Q := by
  have small:∀ x∈groupNaturalFields,x.1<21:=by decide +kernel
  refine ⟨fun x hx=>(desc x.1 (small x hx)).trans (r.words x hx),r.width,r.height,r.bits,
    (desc 15 (by decide)).trans r.mesh,(desc 16 (by decide)).trans r.shift,
    (desc 17 (by decide)).trans r.radix,(desc 18 (by decide)).trans r.place,r.positive,r.budget,r.bounds,
    fun p=>(r.columns p).trans top,fun p=>(r.biases p).trans top,?_⟩
  intro p
  exact ⟨fun j hj=>(columns p j hj).trans ((r.data p).columns j hj),
    fun i hi=>(biases p i hi).trans ((r.data p).biases i hi)⟩

theorem two_final_q_tariff (n L : ℕ) (hn:1≤n) (hL:1≤L) (bits:Nat.clog 2 (2*n)≤L) :
    2*(600*(n+1)^2*(finalBits n+1)+136)+1≤25000*n^2*L := by
  unfold finalBits
  have m:(n+1)^2≤4*n^2:=by nlinarith only [hn,Nat.mul_le_mul hn hn,Nat.mul_le_mul_left n hn]
  have d:4*Nat.clog 2 (2*n)+1≤5*L:=by omega
  have prod:=Nat.mul_le_mul m d
  have ns:1≤n^2:=by simpa [pow_two] using Nat.mul_le_mul hn hn
  have big:1≤n^2*L:=Nat.mul_le_mul ns hL
  nlinarith only [prod,big]
end NLARootBatch.FinalQ
end
