module

public import SpectralRegularisation.Implementation.StructuredSchurUpdateWordsWork
public import SpectralRegularisation.Implementation.StructuredSchurUpdateGeometryWork

@[expose] public section

noncomputable section
namespace NLAStructuredSchurUpdateTail
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLARectangularCropRoot NLAStructuredSchurUpdateProgram NLAStructuredSchurUpdateSetup
open NLAStructuredSchurUpdateWords NLAStructuredSchurUpdateGeometry
open NLASkinnyDenseSetup (readRect_low_frame)

def tailSources : List Program := [
  program leftSubtractArguments,NLARealWordSubtract.subtractProgram,
  program rightSubtractArguments,NLARealWordSubtract.subtractProgram,
  program leftOutputArguments,copyWordsProgram,program rightOutputArguments,copyWordsProgram]

theorem outside_other_output (a b count i : ℕ) (hi : i < count)
    (hSeparate : a+count ≤ b ∨ b+count ≤ a) : a+i < b ∨ b+count ≤ a+i := by
  rcases hSeparate with h|h
  · left;omega
  · right;omega

theorem tail_trace (d : Data) (s : MachineState) (h : Caches d s)
    (hSeparate : d.outU+words d ≤ d.outV ∨ d.outV+words d ≤ d.outU) :
    ∃ ticks final, ChainExecution tailSources s ticks final ∧ ticks ≤ 60*d.n*d.w+48 ∧
      readRect final.memory d.outU d.n d.w = readRect s.memory d.u2 d.n d.w-readRect s.memory (tempCL d) d.n d.w ∧
      readRect final.memory d.outV d.w d.n = readRect s.memory d.v2 d.w d.n-readRect s.memory (tempRB d) d.w d.n ∧
      Caches d final ∧
      (∀ x, freshBase d ≤ x → x < tempU d → final.memory x = s.memory x) ∧
      (∀ x, (x < d.outU ∨ d.outU+words d ≤ x) → (x < d.outV ∨ d.outV+words d ≤ x) →
        (x < tempU d ∨ temporaryEnd d ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1900 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  have hb := temp_bounds d
  have hFU : freshBase d ≤ tempU d := ((hb.1.trans hb.2.1).trans hb.2.2.1).trans hb.2.2.2.1
  have hFV : freshBase d ≤ tempV d := hFU.trans hb.2.2.2.2.1
  have hU2 : d.u2+words d ≤ tempU d := (thin_sources_before_fresh d).2.1.trans hFU
  have hV2 : d.v2+words d ≤ tempV d := (thin_sources_before_fresh d).2.2.2.1.trans hFV
  have hOutU : d.outU+words d ≤ freshBase d := (thin_sources_before_fresh d).2.2.2.2.1
  have hOutV : d.outV+words d ≤ freshBase d := (thin_sources_before_fresh d).2.2.2.2.2
  have hUA : (run leftSubtractArguments {s with pc := 0}).indices 0 = 2*d.n*d.w ∧
      (run leftSubtractArguments {s with pc := 0}).indices 15 = d.u2 ∧
      (run leftSubtractArguments {s with pc := 0}).indices 16 = tempCL d ∧
      (run leftSubtractArguments {s with pc := 0}).indices 17 = tempU d := by
    simp [leftSubtractArguments,run,applyAssignment,value,destination,h.words_eq,h.u2_eq,h.cl_eq,h.u_eq,h.zero,words]
  have hUF (i : ℕ) (hi : 1850 ≤ i) : (run leftSubtractArguments {s with pc := 0}).indices i = s.indices i := by
    apply run_index_outside
    simp [leftSubtractArguments,destination]
    omega
  obtain ⟨tu,u,heU,htU,hUValue,hU,hmU,hiU,hrU⟩ := subtract_call leftSubtractArguments d.n d.w d.u2 (tempCL d) (tempU d) d s h hUA hUF
    (Or.inr hU2) (Or.inr (by change tempR d ≤ tempU d;exact hb.2.2.1.trans hb.2.2.2.1))
  have hLowU (x : ℕ) (hx : x < tempU d) : u.memory x = s.memory x := hmU x (Or.inl hx)
  have hV2Protected := readRect_low_frame s.memory u.memory d.v2 d.w d.n (tempU d)
    (by have hh := (thin_sources_before_fresh d).2.2.2.1.trans hFU;simpa only [words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hh) hLowU
  have hRBProtected := readRect_low_frame s.memory u.memory (tempRB d) d.w d.n (tempU d)
    (by simp [tempU,words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]) hLowU
  have hVA : (run rightSubtractArguments {u with pc := 0}).indices 0 = 2*d.w*d.n ∧
      (run rightSubtractArguments {u with pc := 0}).indices 15 = d.v2 ∧
      (run rightSubtractArguments {u with pc := 0}).indices 16 = tempRB d ∧
      (run rightSubtractArguments {u with pc := 0}).indices 17 = tempV d := by
    simp [rightSubtractArguments,run,applyAssignment,value,destination,hU.words_eq,hU.v2_eq,hU.rb_eq,hU.v_eq,hU.zero,words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  have hVF (i : ℕ) (hi : 1850 ≤ i) : (run rightSubtractArguments {u with pc := 0}).indices i = u.indices i := by
    apply run_index_outside
    simp [rightSubtractArguments,destination]
    omega
  obtain ⟨tv,v,heV,htV,hVValue,hV,hmV,hiV,hrV⟩ := subtract_call rightSubtractArguments d.w d.n d.v2 (tempRB d) (tempV d) d u hU hVA hVF
    (Or.inr (by simpa only [words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hV2))
    (Or.inr (by simpa only [tempU,words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hb.2.2.2.2.1))
  rw [hV2Protected,hRBProtected] at hVValue
  have hLowV (x : ℕ) (hx : x < tempV d) : v.memory x = u.memory x := hmV x (Or.inl hx)
  have hUProtected := readRect_low_frame u.memory v.memory (tempU d) d.n d.w (tempV d) (by rfl) hLowV
  rw [hUValue] at hUProtected
  have hOUA : (run leftOutputArguments {v with pc := 0}).indices 0 = 2*d.n*d.w ∧
      (run leftOutputArguments {v with pc := 0}).indices 15 = tempU d ∧
      (run leftOutputArguments {v with pc := 0}).indices 16 = d.outU := by
    simp [leftOutputArguments,run,applyAssignment,value,destination,hV.words_eq,hV.u_eq,hV.outU_eq,hV.zero,words]
  have hOUF (i : ℕ) (hi : 1850 ≤ i) : (run leftOutputArguments {v with pc := 0}).indices i = v.indices i := by
    apply run_index_outside
    simp [leftOutputArguments,destination]
    omega
  obtain ⟨tou,ou,heOU,htOU,hOUValue,hOU,hmOU,hiOU,hrOU⟩ := copy_call leftOutputArguments d.n d.w (tempU d) d.outU d v hV hOUA hOUF (Or.inl (hOutU.trans hFU))
  rw [hUProtected] at hOUValue
  have hVAfterOU := rectangular_copy_values d.w d.n (tempV d) (tempV d) v.memory ou.memory (by
    intro i hi
    apply hmOU
    right
    change d.outU+words d ≤ tempV d+i
    omega)
  rw [hVValue] at hVAfterOU
  have hOVA : (run rightOutputArguments {ou with pc := 0}).indices 0 = 2*d.w*d.n ∧
      (run rightOutputArguments {ou with pc := 0}).indices 15 = tempV d ∧
      (run rightOutputArguments {ou with pc := 0}).indices 16 = d.outV := by
    simp [rightOutputArguments,run,applyAssignment,value,destination,hOU.words_eq,hOU.v_eq,hOU.outV_eq,hOU.zero,words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  have hOVF (i : ℕ) (hi : 1850 ≤ i) : (run rightOutputArguments {ou with pc := 0}).indices i = ou.indices i := by
    apply run_index_outside
    simp [rightOutputArguments,destination]
    omega
  obtain ⟨tov,final,heOV,htOV,hOVValue,hFinal,hmOV,hiOV,hrOV⟩ := copy_call rightOutputArguments d.w d.n (tempV d) d.outV d ou hOU hOVA hOVF
    (Or.inl (by simpa only [words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hOutV.trans hFV))
  rw [hVAfterOU] at hOVValue
  have hUFinal := rectangular_copy_values d.n d.w d.outU d.outU ou.memory final.memory (by
    intro i hi
    apply hmOV
    have hx := outside_other_output d.outU d.outV (words d) i hi hSeparate
    simpa only [words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hx)
  rw [hOUValue] at hUFinal
  have hAll := NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append (NLAMatrixLinearForms.chainExecution_append heU heV) heOU) heOV
  refine ⟨((tu+tv)+tou)+tov,final,?_,?_,hUFinal,hOVValue,hFinal,?_,?_,?_,?_⟩
  · simpa only [tailSources,List.cons_append,List.nil_append] using hAll
  · change tu ≤ 18*d.n*d.w+4+9 at htU
    change tv ≤ 18*d.w*d.n+4+9 at htV
    change tou ≤ 12*d.n*d.w+3+8 at htOU
    change tov ≤ 12*d.w*d.n+3+8 at htOV
    nlinarith only [htU,htV,htOU,htOV]
  · intro x hx hxU
    have hxV : x < tempV d := hxU.trans_le hb.2.2.2.2.1
    have hxOU : d.outU+2*d.n*d.w ≤ x := hOutU.trans hx
    have hxOV : d.outV+2*d.w*d.n ≤ x := by simpa only [words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hOutV.trans hx
    exact (hmOV x (Or.inr hxOV)).trans ((hmOU x (Or.inr hxOU)).trans ((hmV x (Or.inl hxV)).trans (hmU x (Or.inl hxU))))
  · intro x hxU hxV hxWork
    have hUSub : x < tempU d ∨ tempU d+2*d.n*d.w ≤ x := by
      rcases hxWork with hx|hx
      · exact Or.inl hx
      · right
        change tempV d ≤ x
        exact (Nat.le_add_right (tempV d) (words d)).trans hx
    have hVSub : x < tempV d ∨ tempV d+2*d.w*d.n ≤ x := by
      rcases hxWork with hx|hx
      · exact Or.inl (hx.trans_le hb.2.2.2.2.1)
      · right;simpa only [temporaryEnd,words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hx
    have hxU' : x < d.outU ∨ d.outU+2*d.n*d.w ≤ x := hxU
    have hxV' : x < d.outV ∨ d.outV+2*d.w*d.n ≤ x := by simpa only [words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hxV
    exact (hmOV x hxV').trans ((hmOU x hxU').trans ((hmV x hVSub).trans (hmU x hUSub)))
  · intro i hi;exact (hiOV i (by omega)).trans ((hiOU i (by omega)).trans ((hiV i (by omega)).trans (hiU i (by omega))))
  · intro i hi;exact (hrOV i hi).trans ((hrOU i hi).trans ((hrV i hi).trans (hrU i hi)))

end NLAStructuredSchurUpdateTail
