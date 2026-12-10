module

/- Attributed source port of CauchyQuotientBatchRowWork; original pinned source SHA256 11e37d50567c289b567088d5aac47fdf4d023957aca5a1b8c6407606f75f8206. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyQuotientBatchControlWork

@[expose] public section

noncomputable section
namespace NLAFFTClientCauchyQuotientBatchRow
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLACauchyQuotientBatchProgram NLAFFTClientCauchyQuotientBatchInvariant NLAFFTClientCauchyQuotientBatchControl
open NLAFFTClientPolynomialCoefficientArrayView

theorem row_execute (rows n denominator source output arena row : ℕ) (hr : row<rows)
    (x y : ℕ → ℂ) (hDen : ∀ i<n,y i≠0) (s : MachineState) (hp : s.pc=address 2)
    (hc : Cached rows n denominator source output arena row s)
    (hSourceBefore : source+rows*(2*n) ≤ output) (hDenBefore : denominator+2*n ≤ output)
    (hX : ∀ i<n,NLAPolynomialDegree.readComplex s.memory (source+row*(2*n)) i=x i)
    (hY : ∀ i<n,NLAPolynomialDegree.readComplex s.memory denominator i=y i) :
    ∃ ticks t,execute batchProgram ticks s=some t ∧ t.pc=address 4 ∧ ticks ≤ 31*n+15 ∧
      Cached rows n denominator source output arena row t ∧
      (∀ i<n,NLAPolynomialDegree.readComplex t.memory (output+row*(2*n)) i=x i/y i) ∧
      (∀ z,(z<output+row*(2*n) ∨ output+row*(2*n)+2*n ≤ z) → t.memory z=s.memory z) ∧
      (∀ i,36200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,8 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  let a:=run rowAssignments initial
  let ready:=callResult 2 3 a
  obtain ⟨ea,ha,_⟩:=program_correct rowAssignments initial rfl
  have eSetup:=execute_call 2 3 (program rowAssignments) (by decide) rfl s a hp rowAssignments.length ea ha
  obtain ⟨a0,a15,a16,a17⟩:=row_ready rows n denominator source output arena row s hc
  have hValueEnd:=source_row_before_output rows n source output row hr hSourceBefore
  have hi0 : Cached rows n denominator source output arena row initial:=
    cached_transfer rows n denominator source output arena row s initial hc (fun _ _=>rfl)
  have cacheA : Cached rows n denominator source output arena row a:=row_cached _ _ _ _ _ _ _ initial hi0
  have cacheReady : Cached rows n denominator source output arena row ready:=
    cached_transfer rows n denominator source output arena row a ready cacheA (fun _ _=>rfl)
  obtain ⟨tb,b,eb,hb,cb,_bpc,_bcount,valuesB,mb,ib,rb⟩:=NLAComplexQuotientArray.arrayProgram_correct n
    (source+row*(2*n)) denominator (output+row*(2*n)) x y (Or.inl (by omega)) (Or.inl (by omega)) hDen
      {ready with pc:=0} rfl a0 a15 a16 a17
        (by simpa only [ready,callResult,relocateState,a,initial,run_memory] using hX)
          (by simpa only [ready,callResult,relocateState,a,initial,run_memory] using hY)
  have eRow:=execute_call 3 4 (NLAComplexQuotientArrayProgram.arrayProgram) (by decide) rfl ready b rfl tb eb hb
  have eAll : execute (batchProgram) (rowAssignments.length+1+(tb+1)) s=some (callResult 3 4 b) := by
    rw [execute_add,eSetup,Option.bind_some]
    exact eRow
  have hReadyIndex (i : ℕ) (hi : 36000 ≤ i) : ready.indices i=s.indices i := by
    change (run rowAssignments initial).indices i=s.indices i
    apply run_index_outside
    intro a ha
    have hd : ∀ a∈rowAssignments,destination a<36000:=by simp [rowAssignments,destination]
    have he:=hd a ha
    omega
  have cacheB : Cached rows n denominator source output arena row b:=
    cached_transfer rows n denominator source output arena row ready b cacheReady (fun i hi=>ib i (by omega))
  refine ⟨rowAssignments.length+1+(tb+1),callResult 3 4 b,eAll,rfl,?_,
    cached_transfer rows n denominator source output arena row b _ cacheB (fun _ _=>rfl),valuesB,?_,?_,?_⟩
  · simp only [rowAssignments,List.length_cons,List.length_nil]
    omega
  · intro z hz
    exact (mb z hz).trans (congrFun (run_memory rowAssignments initial) z)
  · intro i hi
    exact (ib i (by omega)).trans (hReadyIndex i (by omega))
  · intro i hi
    exact (rb i hi).trans (congrFun (run_reals rowAssignments initial) i)

end NLAFFTClientCauchyQuotientBatchRow
