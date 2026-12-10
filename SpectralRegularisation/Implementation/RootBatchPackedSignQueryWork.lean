module

public import SpectralRegularisation.Implementation.RootBatchPackedSignGroupLoopWork
public import SpectralRegularisation.Implementation.RootBatchPackedSignColumnsMeaningWork

@[expose] public section

/-! Complete signed query of one preprocessed real matrix group. The
time is linear in all input signs plus the separate output bit costs;
a large radix does not multiply the input-vector charge. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def query := sequenceProgram gather groupCode

theorem packed_sign_query (s : MachineState) (pc : s.pc=0) (bits rows n : ℕ) (H : ℤ)
    (M : ℕ→ℕ→ℤ) (σ : ℕ→ℤ) (H1 : 1≤H) (radixSize : (4*n:ℤ)*H^2<(2^bits:ℕ))
    (bounds : ∀ i<rows,∀ j<n,-H≤M i j ∧ M i j≤H) (signs : ∀ j<n,-H≤σ j ∧ σ j≤H)
    (dim : s.indices 131000=n) (bound : s.registers 131010=(H:ℝ))
    (height : s.indices 131011=rows) (precision : s.indices 131012=bits)
    (zero : s.indices 131022=0) (radix : s.registers 131015=((2^bits:ℕ):ℝ))
    (width : s.registers 131016=((2^bits:ℕ):ℝ)^rows)
    (apart : s.indices 131013+rows≤s.indices 131014)
    (columns : ∀ j<n,column s j=(preparePackedMatrix bits rows n H M).columns j)
    (inputs : ∀ j<n,sign s j=(σ j:ℝ))
    (biasWords : ∀ i<rows,s.memory (s.indices 131013+i)=(preparePackedMatrix bits rows n H M).rowBias i) :
    ∃ t f,execute query t s=some f ∧ Halted query f ∧ t≤11*n+rows*(7*bits+27)+7 ∧
      (∀ i<rows,f.memory (s.indices 131014+i)=s.registers 131017*
        (∑ j∈Finset.range n,(M i j:ℝ)*(σ j:ℝ))) ∧
      (∀ x,(x<s.indices 131014 ∨ s.indices 131014+rows≤x) → f.memory x=s.memory x) := by
  let g : Group:=⟨rows,bits,s.indices 131013,s.indices 131014,(H:ℝ),(∑ j∈Finset.range n,(σ j:ℝ)),
    s.registers 131017,biasedDigit n H M σ⟩
  have ds (i : ℕ) (hi : i<g.rows) : g.digit i<2^g.bits :=
    biasedDigit_bound n rows n (2^bits) H H1 le_rfl radixSize M σ bounds signs i hi
  obtain ⟨mid,ex,hm,rad,sum,mem,ix,reg⟩:=packed_columns_execution s pc bits rows n H M σ dim bound columns inputs
    (fun i hi j hj=>(bounds i hi j hj).1) (fun j hj=>(signs j hj).1)
  have cur : Cursor g s.memory rows mid := by
    refine ⟨(ix _ (by decide)).trans height,(ix _ (by decide)).trans precision,
      ix _ (by decide),ix _ (by decide),(ix _ (by decide)).trans zero,(reg _ (by decide)).trans radix,
      (reg _ (by decide)).trans width,reg _ (by decide),(reg _ (by decide)).trans bound,sum,rad,?_,?_⟩
    · intro i lo hi;change i<rows at hi;omega
    · intro x _;exact congrFun mem.symm x
  obtain ⟨u,last,run,halt,clock,done⟩:=group_loop g s.memory rows mid cur le_rfl apart ds
  have all:=execute_sequence gather groupCode s mid last (11*n+5) u ex hm run
  have stop:=halted_sequence gather groupCode last halt
  refine ⟨_,_,all,stop,?_,?_,?_⟩
  · change u≤rows*(7*bits+27)+1 at clock;omega
  · intro i hi
    have read:=done.written i (Nat.zero_le i) hi
    change last.memory (s.indices 131014+i)=_
    rw [read]
    change s.registers 131017*((biasedDigit n H M σ i:ℝ)-s.memory (s.indices 131013+i)-
      (H:ℝ)*(∑ j∈Finset.range n,(σ j:ℝ)))=_
    rw [biasWords i hi,signed_row_value bits rows n H M σ i hi (fun a ha j hj=>(bounds a ha j hj).1)
      (fun j hj=>(signs j hj).1)]
  · intro x hx
    exact done.preserve x (by simpa only [g,Nat.add_zero] using hx)

end NLARootBatch.Packed
end
