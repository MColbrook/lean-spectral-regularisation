module

public import SpectralRegularisation.Implementation.RootBatchPackedSignPrepareTableMeaningWork

@[expose] public section

/-! Complete physical preprocessing of all radix columns and row biases
in a supplied finite quantized rectangle. No real rounding is used here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed.Prepare
open DeterministicSpectralRegularisation

def tableCode := Scan.code 131045 131041 body

theorem prepare_table (a : MachineState) (pc : a.pc=0) (first : a.indices 131045=0)
    (apart : a.indices 131042+a.indices 131040*a.indices 131041≤a.indices 131043)
    (out : a.indices 131043+a.indices 131040≤a.indices 131044) :
    ∃ t f,execute tableCode t a=some f ∧ Halted tableCode f ∧ t≤a.indices 131041*(15*a.indices 131040+12)+1 ∧
      (∀ j<a.indices 131041,f.memory (a.indices 131044+j)=packedColumn a j) ∧
      (∀ i<a.indices 131040,f.memory (a.indices 131043+i)=partialBias a i (a.indices 131041)) ∧
      (∀ x,(x<a.indices 131043 ∨ a.indices 131043+a.indices 131040≤x) →
        (x<a.indices 131044 ∨ a.indices 131044+a.indices 131041≤x) → f.memory x=a.memory x) := by
  let inv:=fun rem s=>∃ j,j+rem=a.indices 131041 ∧ Table a s j
  have off (s : MachineState) (h : inv 0 s) : ¬s.indices 131045<s.indices 131041:=by
    obtain ⟨j,eq,pos⟩:=h
    rw [pos.pos,pos.indices 131041 (by decide)]
    omega
  have advance (rem : ℕ) (s : MachineState) (h : inv (rem+1) s) :
      s.indices 131045<s.indices 131041 ∧ ∃ t f,execute body t {s with pc:=0}=some f ∧ Halted body f ∧
      t≤15*a.indices 131040+10 ∧ inv rem f:=by
    obtain ⟨j,eq,pos⟩:=h
    obtain ⟨t,f,ex,halt,c,next⟩:=table_next pos (by omega) apart out
    exact ⟨by rw [pos.pos,pos.indices _ (by decide)];omega,t,f,ex,halt,c,j+1,by omega,next⟩
  have h0 : inv (a.indices 131041) a:=⟨0,by omega,table_zero a first⟩
  obtain ⟨t,f,ex,stop,c,done⟩:=Scan.loop inv off advance (a.indices 131041) a h0
  obtain ⟨j,eq,table⟩:=done
  have eq':j=a.indices 131041:=by omega
  rw [eq'] at table
  have aa : {a with pc:=0}=a:=by cases a;simp_all
  rw [aa] at ex
  exact ⟨t,_,ex,stop,c,table.columns,table.biases,table.preserve⟩

theorem correct_prepared_words (a : MachineState) (pc : a.pc=0) (bits rows n : ℕ) (H : ℤ)
    (M : ℕ→ℕ→ℤ) (first : a.indices 131045=0) (rh : a.indices 131040=rows) (nw : a.indices 131041=n)
    (hH : a.registers 131042=(H:ℝ)) (radix : a.registers 131041=((2^bits:ℕ):ℝ))
    (rectangle : ∀ i<rows,∀ j<n,word a i j=(M i j:ℝ))
    (initial : ∀ i<rows,a.memory (a.indices 131043+i)=n*(H:ℝ)^2)
    (apart : a.indices 131042+rows*n≤a.indices 131043) (out : a.indices 131043+rows≤a.indices 131044) :
    ∃ t f,execute tableCode t a=some f ∧ Halted tableCode f ∧ t≤n*(15*rows+12)+1 ∧
      (∀ j<n,f.memory (a.indices 131044+j)=(preparePackedMatrix bits rows n H M).columns j) ∧
      (∀ i<rows,f.memory (a.indices 131043+i)=(preparePackedMatrix bits rows n H M).rowBias i) ∧
      (∀ x,(x<a.indices 131043 ∨ a.indices 131043+rows≤x) →
        (x<a.indices 131044 ∨ a.indices 131044+n≤x) → f.memory x=a.memory x) := by
  obtain ⟨t,f,ex,halt,ct,cols,bias,frame⟩:=prepare_table a pc first (by simpa only [rh,nw] using apart)
    (by simpa only [rh] using out)
  rw [rh,nw] at ct
  refine ⟨t,f,ex,halt,ct,?_,?_,?_⟩
  · intro j hj
    rw [cols j (nw ▸ hj)]
    simp only [packedColumn,rh,radix,hH,preparePackedMatrix]
    apply Finset.sum_congr rfl;intro i hi
    rw [rectangle i (Finset.mem_range.mp hi) j hj]
  · intro i hi
    rw [bias i (rh ▸ hi)]
    simp only [partialBias,nw,hH,initial i hi,preparePackedMatrix]
    have same : (∑ j∈Finset.range n,word a i j)=∑ j∈Finset.range n,(M i j:ℝ):=
      Finset.sum_congr rfl (fun j hj=>rectangle i hi j (Finset.mem_range.mp hj))
    rw [same,add_comm]
  · intro x hb hc;exact frame x (by simpa only [rh] using hb) (by simpa only [nw] using hc)

end NLARootBatch.Packed.Prepare
end
