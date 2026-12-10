module

public import SpectralRegularisation.Implementation.BalancedRecoveryInverseCropDataWork

@[expose] public section

/-! Ordinary padded polynomial words -> genuine executed remainder and compact
copy. This local client needs no inverse/congruence assumption. Its caller
will supply the earlier executed Bezout row and transport the true relation.
No supplied backend, output table, trace or cost certificate is an input. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryInverseCropExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLABalancedRecoveryInverseCropProgram NLABalancedRecoveryInverseCropData

theorem total_clock (a b C m : ℕ) (ha : a ≤ C) (hb : b ≤ 19*m+27) :
    (((9+(a+1))+10)+(b+1))+5 ≤ C+19*m+53 := by omega

theorem index_outside_preparations (radix : ℕ) (args : List Assignment)
    (ha : args=divisionAssignments ∨ args=cropAssignments radix ∨ args=finishAssignments)
    (s : MachineState) (i : ℕ) (hi : 1053 ≤ i)
    (hs : i∉[32007,32008,32013,32014,32015,32016,32017]) :
    (run args {s with pc:=0}).indices i=s.indices i := by
  apply run_index_outside
  intro a ha'
  rcases ha with rfl|rfl|rfl
  · simp [divisionAssignments] at ha'
    rcases ha' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp_all [destination,List.mem_cons] <;> omega
  · simp [cropAssignments] at ha'
    rcases ha' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp_all [destination,List.mem_cons] <;> omega
  · simp [finishAssignments] at ha'
    rcases ha' with rfl|rfl|rfl|rfl <;> simp_all [destination,List.mem_cons] <;> omega

theorem rootProgram_correct (radix m N source inverse A : ℕ) (hRadix : 2 ≤ radix)
    (hMN : m ≤ N) (S Bpoly : ℂ[X]) (hS : S.Monic) (hDegree : S.natDegree=m)
    (hBdegree : Bpoly.degree<(N:WithBot ℕ))
    (hSBefore : source+2*(m+1) ≤ A) (hBBefore : inverse+2*N ≤ A)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 32000=m)
    (hN : s.indices 32005=N) (hSource : s.indices 32002=source)
    (hInverse : s.indices 32004=inverse) (hArena : s.indices 32006=A)
    (hSWords : ∀ i < m+1,readComplex s.memory source i=S.coeff i)
    (hBWords : ∀ i < N,readComplex s.memory inverse i=Bpoly.coeff i) :
    ∃ ticks final,execute (rootProgram radix) ticks s=some final ∧
      Halted (rootProgram radix) final ∧ final.pc=address radix 5 ∧
      ticks ≤ rootClock radix m N+1 ∧ final.indices 0=m ∧
      final.indices 16=compactBase radix m N A ∧ final.indices 17=workspaceEnd radix m N A ∧
      final.indices 32007=compactBase radix m N A ∧ final.indices 32008=workspaceEnd radix m N A ∧
      (∀ i < m,readComplex final.memory (final.indices 16) i=(Bpoly %ₘ S).coeff i) ∧
      (∀ i < m+1,readComplex final.memory source i=S.coeff i) ∧
      (∀ x,x<A ∨ workspaceEnd radix m N A ≤ x → final.memory x=s.memory x) ∧
      (∀ i,1053 ≤ i → i∉[32007,32008,32013,32014,32015,32016,32017] →
        final.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → final.registers i=s.registers i) := by
  let u:=prepared radix 0 1 divisionAssignments s
  obtain ⟨hUN,hUU,hUB,hUS,hUA,hZero,hOne,hTwo,hUMemory,hUReals,hUIndices⟩:=
    division_values m N source inverse A s hM hN hSource hInverse hArena
  have hSetupRun : execute (rootProgram radix) 9 s=some u := by
    have h:=prepared_execute radix 0 1 divisionAssignments (by decide) rfl s (by simpa [address] using hpc)
    simpa only [(assignment_lengths radix).1] using h
  have hSDegree : S.degree<((m+1:ℕ):WithBot ℕ) := by
    rw [degree_eq_natDegree hS.ne_zero,hDegree]
    exact_mod_cast (Nat.lt_succ_self m)
  obtain ⟨td,v,hDivRun,hDivHalt,hDivPc,hP,hWB,hDeg,hL,hMP,hLP,hPos,hBound,hQuot,hRem,
    hDivMemory,hDivIndices,hDivReals,hDivCost⟩:=
    NLAFastMonicDivisionMachine.divisionProgram_correct (NLAToomRootProgram.rootProgram radix)
      (NLAToomRootExecution.scratchWords radix) (NLAToomRootExecution.rootClock radix)
      (NLAToomProductBackend.productBackend radix hRadix) N (m+1) inverse source A
      hBBefore hSBefore Bpoly S hS hBdegree hSDegree {u with pc:=0} rfl
      hUN hUU hUB hUS hUA (by simpa only [u,prepared,callResult,relocateState,hUMemory] using hBWords)
      (by simpa only [u,prepared,callResult,relocateState,hUMemory] using hSWords)
  have hP' : v.indices 1024=capacity m N := by simpa only [hDegree,capacity] using hP
  have hWB' : v.indices 1026=quotientWork m N A := by simpa only [hDegree,quotientWork] using hWB
  let v':=callResult radix 1 2 v
  have hDiv : execute (rootProgram radix) (td+1) u=some v' :=
    execute_call radix 1 2 _ (by decide) rfl u v rfl td hDivRun hDivHalt
  have hVM : v'.indices 32000=m :=
    (hDivIndices 32000 (by decide)).trans ((hUIndices 32000 (by decide)).trans hM)
  have hVA : v'.indices 32006=A :=
    (hDivIndices 32006 (by decide)).trans ((hUIndices 32006 (by decide)).trans hArena)
  have hVZero : v'.indices 32013=0 := (hDivIndices 32013 (by decide)).trans hZero
  have hVOne : v'.indices 32014=1 := (hDivIndices 32014 (by decide)).trans hOne
  have hVTwo : v'.indices 32015=2 := (hDivIndices 32015 (by decide)).trans hTwo
  let c:=prepared radix 2 3 (cropAssignments radix) v'
  obtain ⟨hCP,hCM,hCR,hCD,hCOutput,hCMemory,hCReals,hCIndices⟩:=
    crop_values radix m (capacity m N) (quotientWork m N A) A v' hVM hP' hWB' hVA hVZero hVOne hVTwo
  have hCrop : execute (rootProgram radix) 10 v'=some c := by
    have h:=prepared_execute radix 2 3 (cropAssignments radix) (by decide) rfl v' rfl
    simpa only [(assignment_lengths radix).2.1] using h
  have hCBase : c.indices 17=compactBase radix m N A:=hCD
  have hCStored : c.indices 32007=compactBase radix m N A:=hCOutput
  have hCropMemory : c.memory=v.memory:=hCMemory
  have hRWords : ∀ i < m,readComplex c.memory (A+2*(m+1)) i=(Bpoly %ₘ S).coeff i := by
    intro i hi
    rw [hCropMemory]
    simpa only [hDegree] using hRem i (hi.trans_le hMN)
  have hSep : m=0 ∨ compactBase radix m N A+2*m ≤ A+2*(m+1) ∨
      A+2*(m+1)+2*m ≤ compactBase radix m N A :=
    Or.inr (Or.inr (compact_base_after_remainder radix m N A hMN))
  obtain ⟨tc,w,hCopyRun,hCopyHalt,hCopyPc,hCopy,hCopyCost⟩:=
    NLAPolynomialPadCopy.padCopyProgram_correct m m (A+2*(m+1)) (compactBase radix m N A)
      (Bpoly %ₘ S) le_rfl hSep {c with pc:=0} rfl hCP hCM hCR hCBase hRWords
  let w':=callResult radix 3 4 w
  have hCopyRoot : execute (rootProgram radix) (tc+1) c=some w' :=
    execute_call radix 3 4 _ (by decide) rfl c w rfl tc hCopyRun hCopyHalt
  have hWM : w'.indices 32000=m := (hCopy.indices 32000 (by decide)).trans
    ((hCIndices 32000 (by decide)).trans hVM)
  have hWOutput : w'.indices 32007=compactBase radix m N A :=
    (hCopy.indices 32007 (by decide)).trans hCStored
  have hWZero : w'.indices 32013=0 := (hCopy.indices 32013 (by decide)).trans
    ((hCIndices 32013 (by decide)).trans hVZero)
  have hWTwo : w'.indices 32015=2 := (hCopy.indices 32015 (by decide)).trans
    ((hCIndices 32015 (by decide)).trans hVTwo)
  let final:=prepared radix 4 5 finishAssignments w'
  obtain ⟨hFinalBase,hFinalFront,hFinalStored,hFinalMemory,hFinalReals,hFinalIndices⟩:=
    finish_values m (compactBase radix m N A) w' hWM hWOutput hWZero hWTwo
  have hFinalBase' : final.indices 16=compactBase radix m N A:=hFinalBase
  have hFinalMemory' : final.memory=w.memory:=hFinalMemory
  have hFinish : execute (rootProgram radix) 5 w'=some final := by
    have h:=prepared_execute radix 4 5 finishAssignments (by decide) rfl w' rfl
    simpa only [(assignment_lengths radix).2.2] using h
  have h1:=NLAScalarTrialSelector.execute_trans _ 9 (td+1) s u v' hSetupRun hDiv
  have h2:=NLAScalarTrialSelector.execute_trans _ (9+(td+1)) 10 s v' c h1 hCrop
  have h3:=NLAScalarTrialSelector.execute_trans _ ((9+(td+1))+10) (tc+1) s c w' h2 hCopyRoot
  have hAll:=NLAScalarTrialSelector.execute_trans _ (((9+(td+1))+10)+(tc+1)) 5 s w' final h3 hFinish
  have hOldClock := hDivCost
  simp only [hDegree] at hOldClock
  have hClock : (((9+(td+1))+10)+(tc+1))+5 ≤ rootClock radix m N+1 := by
    have h:=total_clock td tc _ m hOldClock hCopyCost
    simpa only [rootClock,capacity,Nat.add_assoc] using h
  have hFinalCount : final.indices 0=m := (hFinalIndices 0 (by decide)).trans hCopy.count
  have hOutput : final.indices 32007=compactBase radix m N A :=
    (hFinalIndices 32007 (by decide)).trans hWOutput
  have hMemory : ∀ x,x<A ∨ workspaceEnd radix m N A ≤ x → final.memory x=s.memory x := by
    intro x hx
    have hXA : x<A ∨ compactBase radix m N A ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl hx
      · exact Or.inr ((Nat.le_add_right _ _).trans hx)
    have hBefore : A ≤ compactBase radix m N A := by
      have h:=compact_base_after_remainder radix m N A hMN;omega
    have hCopyOutside : x<compactBase radix m N A ∨ compactBase radix m N A+2*m ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl (hx.trans_le hBefore)
      · exact Or.inr hx
    have hd : v.memory x=u.memory x := by
      apply hDivMemory
      simpa only [hDegree,←division_front_eq_compact_base,quotientWork,capacity] using hXA
    exact (congrFun hFinalMemory x).trans ((hCopy.memory x hCopyOutside).trans
      ((congrFun hCMemory x).trans (hd.trans (congrFun hUMemory x))))
  refine ⟨_,final,hAll,root_halted radix final rfl,rfl,hClock,hFinalCount,hFinalBase,hFinalFront,
    hOutput,hFinalStored,?_,?_,hMemory,?_,?_⟩
  · intro i hi
    rw [hFinalBase']
    have h:=hCopy.coefficients i hi
    rw [truncate_remainder m Bpoly S hS hDegree] at h
    exact (congrArg (fun mem=>readComplex mem (compactBase radix m N A) i) hFinalMemory').trans h
  · intro i hi
    have hRe:=hMemory (source+2*i) (Or.inl (by omega))
    have hIm:=hMemory (source+2*i+1) (Or.inl (by omega))
    simpa only [readComplex,hRe,hIm] using hSWords i hi
  · intro i hi hs
    have hF:=index_outside_preparations radix finishAssignments (Or.inr (Or.inr rfl)) w' i hi hs
    have hC:=index_outside_preparations radix (cropAssignments radix) (Or.inr (Or.inl rfl)) v' i hi hs
    have hS:=index_outside_preparations radix divisionAssignments (Or.inl rfl) s i hi hs
    exact hF.trans ((hCopy.indices i (by omega)).trans (hC.trans ((hDivIndices i hi).trans hS)))
  · intro i hi
    exact (congrFun hFinalReals i).trans ((hCopy.registers i (by omega)).trans
      ((congrFun hCReals i).trans ((hDivReals i hi).trans (congrFun hUReals i))))

end NLABalancedRecoveryInverseCropExecution
end
