module

public import SpectralRegularisation.Implementation.RootBatchQRSignGatherProgressWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode NLARootBatch.Gather

theorem sign_row_flatten (mem : ℕ→ℝ) (base n i j : ℕ) :
    NLAPolynomialDegree.readComplex mem (base+2*(i*n)) j=NLAPolynomialDegree.readComplex mem base (i*n+j):=by
  apply Complex.ext <;> simp only [NLAPolynomialDegree.readComplex] <;> congr 1 <;> ring

theorem gather_sign_group_originals (a : MachineState) (pc : a.pc=0) (side : Bool) (n m : ℕ) (lab : ℕ→ℕ)
    (valid : SignGatherInput a side lab n m) (npos : 0<n) (start : a.indices 179011=0)
    (total : a.indices 179001=m) (one : a.indices 179014=1) :
    ∃ t f,execute (signGatherScan side) t a=some f ∧ Halted (signGatherScan side) f ∧
      t≤m*(28*n+64+11*Nat.clog 2 (n+1))+1 ∧ f.indices 179011=m ∧ f.indices 31=a.indices 31 ∧
      (∀ i<m,∀ k<n,NLAPolynomialDegree.readComplex f.memory (a.indices 179031) (i*n+k)=signOriginalEntry a side n (lab i) k) ∧
      (∀ x,(x<a.indices 179031 ∨ a.indices 179031+2*(m*n)≤x) → f.memory x=a.memory x) ∧
      ∀ k,179000≤k → k<179040 → k≠179020 → k≠179021 → k≠179011 → f.indices k=a.indices k:=by
  have init : SignGatherProgress a a side lab n 0:=⟨fun _ _ _ _ _ _=>rfl,rfl,rfl,fun _ _=>rfl,fun _ h=>by omega⟩
  have body (i : ℕ) (s : MachineState) (lt : i<m) (_ : s.pc=0) (ix : s.indices 179011=i)
      (ct : s.indices 179001=m) (unit : s.indices 179014=1) (cur : SignGatherProgress a s side lab n i):=
    sign_gather_next valid npos lt ix ct unit cur
  obtain ⟨t,f,go,stop,idx,_,_,out,time⟩:=counted_by_cost (signGatherScan side) 179011 179001 179014
    0 1 ((signGatherSelectedRow side).length+1) m (fun i=>i*(28*n+64+11*Nat.clog 2 (n+1)))
    (by decide) (by decide) (guard_at ..) (fun i s=>SignGatherProgress a s side lab n i)
    body m 0 a (by omega) pc start total one init
  refine ⟨t,f,go,code_halted _ _ _ _ _ stop,by simpa using time,idx,out.front,?_,out.outside,out.control⟩
  intro i hi j hj;rw [←sign_row_flatten];exact out.rows i hi j hj
end NLARootBatch.Packed
end
