module

public import SpectralRegularisation.Implementation.RootBatchPhysicalRatioWork
public import SpectralRegularisation.Implementation.IndividualPhysicalSignsTranslatedWork

@[expose] public section

/-! Sign selection uses squared energy ratios, invariant under an
individual rescaling of each input row. Thus the actual machine may read
unnormalized cofactor rows; norm divisions used to compare with the true
eigenvectors are purely mathematical. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation
open scoped BigOperators

theorem sign_good_mul {n : ℕ} (x : Fin n→ℂ) (a : Fin n→ℝ) (c : ℂ)
    (h : (∑ j,Complex.normSq (x j))≤4*Complex.normSq (∑ j,(a j:ℂ)*x j)) :
    (∑ j,Complex.normSq (c*x j))≤4*Complex.normSq (∑ j,(a j:ℂ)*(c*x j)) := by
  have eq : (∑ j,(a j:ℂ)*(c*x j))=c*(∑ j,(a j:ℂ)*x j):=by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
  rw [eq,Complex.normSq_mul]
  simp only [Complex.normSq_mul,←Finset.mul_sum]
  simpa [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left h (Complex.normSq_nonneg c)

theorem rescale_stored_signs {m n k : ℕ} (l r : Fin n→Fin m→ℂ) (cl cr : Fin m→ℂ) (mem : ℕ→ℝ)
    (h : ComputedSignDirections true (fun _ : Fin m=>(1:ℝ)) l r mem k) :
    ComputedSignDirections true (fun _ : Fin m=>(1:ℝ)) (fun j i=>cl i*l j i) (fun j i=>cr i*r j i) mem k := by
  classical
  refine ⟨h.witness,h.scaled,h.leftSigns,h.rightSigns,h.entries,h.normLeft,h.normRight,?_⟩
  refine h.retained.trans (Finset.sum_le_sum (fun i _=>?_))
  split_ifs with good both both
  · rfl
  · exact (both ⟨sign_good_mul _ _ (cl i) good.1,sign_good_mul _ _ (cr i) good.2⟩).elim
  · norm_num
  · rfl

def unitSignsCode := marshalledDirectionsProgram 1 true true
def shiftedSignsCode := NLAMemoryBaseCompiler.compile 110900 110901 unitSignsCode

theorem unit_signs_fresh : NLAMemoryBaseCompiler.Fresh 110900 110901 unitSignsCode := by
  have ok : unitSignsCode.all (NLAIndividualPhysicalSigns.freshInstructionCheck 110900 110901)=true:=by decide +kernel
  refine ⟨by decide,?_⟩
  intro i hi
  exact NLAIndividualPhysicalSigns.freshInstructionCheck_sound _ _ _ ((List.all_eq_true.mp ok) i hi)

theorem physical_unit_signs {m n : ℕ} (hm : 1≤m) (hn : 1≤n) (l r : Fin m→Fin n→ℂ)
    (L R b : ℕ) (a : MachineState) (pc : a.pc=0) (base : a.indices 110900=b)
    (conv : ConventionalSignInputs true (fun _ : Fin m=>(1:ℝ)) l r L R 0 (NLAMemoryBaseCompiler.logicalView b a))
    (lp : ∀ i,0<∑ j,Complex.normSq (l i j)) (rp : ∀ i,0<∑ j,Complex.normSq (r i j)) :
    ∃ (k t : ℕ) (logic f : MachineState),
      execute shiftedSignsCode (2*t) a=some f ∧ Halted shiftedSignsCode f ∧ t≤1700*n*m ∧
      NLAMemoryBaseCompiler.StateRel 110900 110901 b logic f ∧
      (∀ x,x<b→f.memory x=a.memory x) ∧
      (∀ x,scaledOutputBase m n+2*n≤x→f.memory (b+x)=a.memory (b+x)) ∧
      ComputedSignDirections true (fun _ : Fin m=>(1:ℝ)) (fun j i=>l i j) (fun j i=>r i j) logic.memory k := by
  have marshal (z : ℂ) : marshalComplex 1 z=z:=by apply Complex.ext <;> simp [marshalComplex]
  obtain ⟨k,t,logic,he,hl,cs,frame,_,rate⟩:=marshalledDirectionsProgram_correct 1 true true
    (fun _ : Fin m=>(1:ℝ)) l r L R 0 (NLAMemoryBaseCompiler.logicalView b a) hn rfl conv
    (fun _=>by norm_num) (fun i=>by simpa only [marshal] using lp i) (fun i=>by simpa only [marshal] using rp i)
  obtain ⟨f,ex,rel,pre⟩:=NLAMemoryBaseCompiler.execute_compile unit_signs_fresh
    (NLAMemoryBaseCompiler.initial_relation 110900 110901 b a pc base) he
  refine ⟨k,t,logic,f,ex,NLAMemoryBaseCompiler.halted_compile rel hl,marshalledDirections_instruction_bound true _ _ _ hm hn rate,rel,pre,?_,?_⟩
  · intro x hx
    exact (rel.memory x).trans (frame x hx)
  · simpa only [marshal] using cs

end NLARootBatch
end
