module

/- Attributed source port of BatchedCoreStoppedCrossCallWork; original pinned source SHA256 4ef3cfc94dced9f5ec01f52021707f7ed2859e71cefe5d6389323667fe95b3f6. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedControlFramesWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedSourceWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedCrossCall
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedProgram NLAFFTClientBatchedCoreStoppedCode
open NLAFFTClientBatchedCoreStoppedData NLAFFTClientBatchedCoreStoppedCache NLAFFTClientBatchedCoreStoppedArguments
open NLAFFTClientBatchedCoreStoppedControl NLAFFTClientBatchedCoreStoppedControlFrames NLAFFTClientBatchedCoreStoppedSource
open NLAFFTClientBatchedCoreHalfSwapCoefficient NLAFFTClientBatchedCoreCrossPackingCoefficient
open NLAFFTClientPolynomialCoefficientArrayView
variable {q R : ℕ}

def crossClock (L : Layout) (g h : ℕ) : ℕ :=
  24*h*(L.alpha*g)+(L.beta*g)*(24*h+26)+73

theorem cross_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (level g h shift vs ws : ℕ)
    (s : MachineState) (hp : s.pc=address K scheme 6)
    (hc : Progress L level g (2*h) shift vs ws s) (hh : s.indices 26027=h)
    (hMass : g*(2*h)=L.halfPrecision)
    (hVBefore : vs+4*h*(L.alpha*g) ≤ slotLeft L (level+1))
    (hWBefore : ws+4*h*(L.beta*g) ≤ slotLeft L (level+1)) :
    ∃ ticks t,execute (stoppedProgram K scheme) ticks s=some t ∧ t.pc=address K scheme 1 ∧
      ticks ≤ crossClock L g h ∧
      Progress L (level+1) (2*g) h (shift+h) (slotLeft L (level+1)) (slotRight L (level+1)) t ∧
      Rows t.memory (slotLeft L (level+1)) (L.alpha*(2*g)) h
        (leftChild h (fun row=>rowPolynomial s.memory vs (2*h) row)) ∧
      Rows t.memory (slotRight L (level+1)) (L.beta*(2*g)) h
        (rightChild h (fun row=>rowPolynomial s.memory ws (2*h) row)) ∧
      (∀ z,(z<slotLeft L (level+1) ∨ slotLeft L (level+1)+4*h*(L.alpha*g) ≤ z) →
        (z<slotRight L (level+1) ∨ slotRight L (level+1)+4*h*(L.beta*g) ≤ z) → t.memory z=s.memory z) ∧
      (∀ i,27000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨a,ea,pa,ca,ma,ra,ia⟩:=setup_execute K scheme L level g (2*h) shift vs ws 6 7
    crossAssignments (by decide) rfl (Or.inr (Or.inr (Or.inl rfl))) s hp hc
  change execute (stoppedProgram K scheme) 13 s=some a at ea
  have hc0 : Progress L level g (2*h) shift vs ws {s with pc:=0} :=
    progress_transfer L level g (2*h) shift vs ws s _ hc (fun _ _=>rfl)
  have hv:=cross_values L level g (2*h) shift vs ws h {s with pc:=0} hc0 hh
  obtain ⟨a0,a1,a2,a3,a15,a16,a17,a18⟩:=hv
  have hOutputs : slotLeft L (level+1)+4*h*(L.alpha*g) ≤ slotRight L (level+1) := by
    have hs:=slot_left_end L (level+1) g (2*h) hMass
    nlinarith only [hs]
  have haSaved : a.indices 26027=h := by
    rw [ia,cross_keeps_saved_half]
    exact hh
  have hRowsV : Rows {a with pc:=0}.memory vs (L.alpha*g) (2*h)
      (fun row=>rowPolynomial s.memory vs (2*h) row) := by
    simpa only [ma] using rows_of_words s.memory vs (L.alpha*g) (2*h)
  have hRowsW : Rows {a with pc:=0}.memory ws (L.beta*g) (2*h)
      (fun row=>rowPolynomial s.memory ws (2*h) row) := by
    simpa only [ma] using rows_of_words s.memory ws (L.beta*g) (2*h)
  obtain ⟨tc,b,eb,hb,cb,hV,hW,b0,b1,b2,b3,b15,b16,mb,ib,rb⟩:=
    executed_cross_polynomials L.alpha L.beta g h vs ws (slotLeft L (level+1)) (slotRight L (level+1))
      {a with pc:=0} _ _ hRowsV hRowsW hVBefore hWBefore hOutputs rfl
      (by simpa only [ia] using a0) (by simpa only [ia] using a1)
      (by simpa only [ia] using a2) (by simpa only [ia] using a3)
      (by simpa only [ia] using a15) (by simpa only [ia] using a16)
      (by simpa only [ia] using a17) (by simpa only [ia] using a18)
  have ec:=execute_call K scheme 7 8 NLAFFTClientBatchedCoreCrossPackingProgram.packingProgram
    (by decide) rfl a b pa tc eb hb
  let u:=callResult K scheme 7 8 b
  have cu : Progress L level g (2*h) shift vs ws u :=
    progress_high_frame L level g (2*h) shift vs ws 12600 {a with pc:=0} u
      (progress_transfer L level g (2*h) shift vs ws a _ ca (fun _ _=>rfl)) (by decide) ib
  have huSaved : u.indices 26027=h := (ib 26027 (by decide)).trans haSaved
  let final:=run advanceAssignments {u with pc:=0}
  let t:=callResult K scheme 8 1 final
  have ed : execute (stoppedProgram K scheme) 7 u=some t :=
    assignments_execute K scheme 8 1 advanceAssignments (by decide) rfl u rfl
  have cv : Progress L (level+1) (2*g) h (shift+h) (slotLeft L (level+1)) (slotRight L (level+1)) final :=
    advance_values L level g (2*h) shift vs ws h {u with pc:=0}
      (progress_transfer L level g (2*h) shift vs ws u _ cu (fun _ _=>rfl)) huSaved b2 b3 b15 b16
  have mt : t.memory=b.memory := run_memory advanceAssignments {u with pc:=0}
  have rt : t.registers=b.registers := run_reals advanceAssignments {u with pc:=0}
  refine ⟨13+((tc+1)+7),t,?_,rfl,by dsimp only [crossClock];omega,
    progress_transfer L (level+1) (2*g) h (shift+h) (slotLeft L (level+1)) (slotRight L (level+1)) final t cv (fun _ _=>rfl),
    ?_,?_,?_,?_,?_⟩
  · rw [execute_add,ea,Option.bind_some,execute_add,ec,Option.bind_some]
    exact ed
  · simpa only [mt] using hV
  · simpa only [mt] using hW
  · intro z hzV hzW
    exact (congrFun mt z).trans ((mb z hzV hzW).trans (congrFun ma z))
  · intro i his
    change (run advanceAssignments {u with pc:=0}).indices i=s.indices i
    have hAdvance : (run advanceAssignments {u with pc:=0}).indices i=u.indices i := by
      apply run_index_outside
      intro a ha
      have hw : ∀ a∈advanceAssignments,destination a<27000 := by simp [advanceAssignments,destination]
      have hd:=hw a ha
      omega
    rw [hAdvance]
    change b.indices i=s.indices i
    rw [ib i (by omega),ia]
    apply run_index_outside
    intro a ha
    have hw : ∀ a∈crossAssignments,destination a<27000 := by simp [crossAssignments,destination]
    have hd:=hw a ha
    omega
  · intro i his
    exact (congrFun rt i).trans ((rb i his).trans (congrFun ra i))

end NLAFFTClientBatchedCoreStoppedCrossCall
