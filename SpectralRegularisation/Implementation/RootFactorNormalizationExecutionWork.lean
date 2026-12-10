module

public import SpectralRegularisation.Implementation.RootFactorNormalizationProgramWork

@[expose] public section

/-! Ordinary saved parent metadata and physical factor words execute all seven
normalization sources. The saved frame and both normalized factors precede one
reusable child arena. No child trace, normalized array or clock witness is input.
Attribution: ROOT's frame80, ChildNormalization, static sequence and pointer
stores are reused by their checked contracts; imported proof credit is zero. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFactorNormalization
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLANaturalIndexCode NLAUniformMatrixScheduler NLARootRecursiveFrames
  NLARootCircleNormalizationMath NLARootFactorReturn

def innerSource (front : ℕ) : ℕ := front+18
def outerSource (radix k front : ℕ) : ℕ :=
  NLARootCirclePreparationProgram.workspaceEnd radix k (innerSource front)
def childArena (radix m k front : ℕ) : ℕ :=
  NLARootCirclePreparationProgram.workspaceEnd radix (m-k) (outerSource radix k front)
def privateIndices : List ℕ := NLARootChildNormalization.privateIndices++
  [33510,33511,33512,33513,33514,33516,33517]

structure Output (radix m b source arena top phase B k Fo Go tag front : ℕ)
    (p q : ℂ[X]) (initial final : MachineState) : Prop where
  inner_pointer : final.indices 33511=innerSource front
  outer_pointer : final.indices 33512=outerSource radix k front
  arena_pointer : final.indices 33513=childArena radix m k front
  stack_pointer : final.indices 5=front+18
  frame_pointer : final.indices 33510=front
  inner_monic : (normalizedCircle k 0 2 p).Monic
  inner_degree : (normalizedCircle k 0 2 p).natDegree=k
  inner_unit : ∀ z,(normalizedCircle k 0 2 p).IsRoot z → ‖z‖ ≤ 1
  outer_monic : (normalizedCircle (m-k) 0 2 q).Monic
  outer_degree : (normalizedCircle (m-k) 0 2 q).natDegree=m-k
  outer_unit : ∀ z,(normalizedCircle (m-k) 0 2 q).IsRoot z → ‖z‖ ≤ 1
  inner_words : ∀ i<k+1,readComplex final.memory (innerSource front) i=
    (normalizedCircle k 0 2 p).coeff i
  outer_words : ∀ i<m-k+1,readComplex final.memory (outerSource radix k front) i=
    (normalizedCircle (m-k) 0 2 q).coeff i
  inner_end : innerSource front+2*(k+1) ≤ childArena radix m k front
  outer_end : outerSource radix k front+2*(m-k+1) ≤ childArena radix m k front
  saved_words : ∀ i<16,final.memory (front+i)=
    ((returnWords m b source arena top phase B k (innerSource front)
      (outerSource radix k front) 0 0 Fo Go tag).getD i 0:ℝ)
  saved_centre_re : final.memory (front+16)=initial.registers 6100
  saved_centre_im : final.memory (front+17)=initial.registers 6101
  parent_cache : ParentCache m b source arena top phase final
  precision_cache : final.indices 33309=B
  count_cache : final.indices 32009=k
  tag_cache : final.indices 32011=tag
  inner_source_cache : final.indices 32040=Fo
  outer_source_cache : final.indices 32041=Go
  memory_prefix : ∀ x,x<front → final.memory x=initial.memory x
  index_frame : ∀ i,3610 ≤ i → i∉privateIndices → final.indices i=initial.indices i
  high_indices : ∀ i,40000 ≤ i → final.indices i=initial.indices i
  real_frame : ∀ i,6200 ≤ i → final.registers i=initial.registers i

theorem read_before (u v : ℕ→ℝ) (limit base count i : ℕ)
    (h : ∀ x,x<limit → u x=v x) (hEnd : base+2*count ≤ limit) (hi : i<count) :
    readComplex u base i=readComplex v base i := by
  unfold readComplex
  rw [h _ (by omega),h _ (by omega)]

theorem read_after (u v : ℕ→ℝ) (limit base i : ℕ)
    (h : ∀ x,limit ≤ x → u x=v x) (hBase : limit ≤ base) :
    readComplex u base i=readComplex v base i := by
  unfold readComplex
  rw [h _ (by omega),h _ (by omega)]

theorem normalizationProgram_correct (radix m b source arena top phase B k Fo Go tag front : ℕ)
    (hRadix : 2 ≤ radix) (hk : k ≤ m)
    (p q : ℂ[X]) (hp : p.Monic) (hdp : p.natDegree=k)
    (hq : q.Monic) (hdq : q.natDegree=m-k)
    (hpRoots : ∀ z,p.IsRoot z → ‖z‖ ≤ 2) (hqRoots : ∀ z,q.IsRoot z → ‖z‖ ≤ 2)
    (hFoEnd : Fo+2*(k+1) ≤ front) (hGoEnd : Go+2*(m-k+1) ≤ front)
    (initial : MachineState) (hpc : initial.pc=0)
    (hCache : ParentCache m b source arena top phase initial) (hB : initial.indices 33309=B)
    (hK : initial.indices 32009=k) (hFo : initial.indices 32040=Fo)
    (hGo : initial.indices 32041=Go) (hTag : initial.indices 32011=tag)
    (hFront : initial.indices 32044=front)
    (hPWords : ∀ i<k+1,readComplex initial.memory Fo i=p.coeff i)
    (hQWords : ∀ i<m-k+1,readComplex initial.memory Go i=q.coeff i) :
    ∃ ticks final,execute (normalizationProgram radix) ticks initial=some final ∧
      Halted (normalizationProgram radix) final ∧ final.pc=size radix ∧
      ticks ≤ clock radix m k ∧ Output radix m b source arena top phase B k Fo Go tag front p q initial final := by
  let A:=innerSource front
  let W:=outerSource radix k front
  let Z:=childArena radix m k front
  obtain ⟨r1,hRun1,hHalt1,hPc1,hTop1,hBase1,hSaved1,hCRe1,hCIm1,hMem1,hIndex1,hHigh1,hReal1⟩:=
    NLARootFactorFrame.frameProgram_correct_with_metadata m b source arena top phase B k Fo Go tag front
      {initial with pc:=0} rfl hCache hB hK hFo hGo hTag hFront
  let r2:=run innerAssignments {r1 with pc:=0}
  obtain ⟨hRun2,hHalt2,hPc2⟩:=program_correct innerAssignments {r1 with pc:=0} rfl
  have hMem2 : r2.memory=r1.memory := run_memory _ _
  have hReal2 : r2.registers=r1.registers := run_reals _ _
  have hKeep2 (i : ℕ) (hi : 3610 ≤ i) (hOut : i∉privateIndices) : r2.indices i=initial.indices i := by
    have hout : i∉[33514,33511,33512,33513] := by
      simp only [privateIndices,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at hOut ⊢
      tauto
    have hnot : i≠33510 := by intro h;apply hOut;simp [privateIndices,h]
    exact (assignment_frame _ (Or.inl rfl) _ i hi hout).trans (hIndex1 i (by omega) hnot)
  have hK1 : r1.indices 32009=k := (hIndex1 _ (by decide) (by decide)).trans hK
  have hFo1 : r1.indices 32040=Fo := (hIndex1 _ (by decide) (by decide)).trans hFo
  obtain ⟨hCount2,hSource2,hArena2,hTop2⟩:=inner_values k Fo {r1 with pc:=0} hK1 hFo1
  have hWords2 : ∀ i<k+1,readComplex r2.memory Fo i=p.coeff i := by
    intro i hi;rw [hMem2]
    rw [read_before r1.memory initial.memory front Fo (k+1) i (fun x hx=>hMem1 x (Or.inl hx)) hFoEnd hi]
    exact hPWords i hi
  obtain ⟨t3,r3,hRun3,hHalt3,hPc3,hClock3,hCount3,hSource3,hArena3,hSpare3,hTop3,hSpan3,
      hMonic3,hDegree3,hUnit3,hWords3,hMem3,hIndex3,hReal3⟩:=
    NLARootChildNormalization.normalizationProgram_correct radix k Fo A hRadix p hp hdp hpRoots
      (by dsimp [A,innerSource];omega) {r2 with pc:=0} rfl hCount2 hSource2
      (by exact hArena2.trans hTop1) hWords2
  have hSpan3' : A+2*(k+1) ≤ W := by simpa only [hArena3,W,outerSource,A] using hSpan3
  have hAW : A ≤ W := by omega
  have hKeep3 (i : ℕ) (hi : 3610 ≤ i) (hOut : i∉privateIndices) : r3.indices i=initial.indices i := by
    have hout : i∉NLARootChildNormalization.privateIndices := by
      intro h;exact hOut (List.mem_append_left _ h)
    exact (hIndex3 i hi hout).trans (hKeep2 i hi hOut)
  let r4:=run middleAssignments {r3 with pc:=0}
  obtain ⟨hRun4,hHalt4,hPc4⟩:=program_correct middleAssignments {r3 with pc:=0} rfl
  have hMem4 : r4.memory=r3.memory := run_memory _ _
  have hReal4 : r4.registers=r3.registers := run_reals _ _
  obtain ⟨hInner4,hCount4,hSource4,hArena4,hTop4⟩:=middle_values m k Go A {r3 with pc:=0}
    ((hKeep3 _ (by decide) (by decide)).trans hCache.1)
    ((hKeep3 _ (by decide) (by decide)).trans hK)
    ((hKeep3 _ (by decide) (by decide)).trans hGo) hSource3
  have hPrefix3 : ∀ x,x<front → r3.memory x=initial.memory x := by
    intro x hx
    exact (hMem3 x (Or.inl (by dsimp [A,innerSource];omega))).trans
      ((congrFun hMem2 x).trans (hMem1 x (Or.inl hx)))
  have hWords4 : ∀ i<m-k+1,readComplex r4.memory Go i=q.coeff i := by
    intro i hi;rw [hMem4,read_before r3.memory initial.memory front Go (m-k+1) i hPrefix3 hGoEnd hi]
    exact hQWords i hi
  have hKeep4 (i : ℕ) (hi : 3610 ≤ i) (hOut : i∉privateIndices) : r4.indices i=initial.indices i := by
    have hout : i∉[33514,33511,33512,33513] := by
      simp only [privateIndices,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at hOut ⊢;tauto
    exact (assignment_frame _ (Or.inr (Or.inl rfl)) _ i hi hout).trans (hKeep3 i hi hOut)
  obtain ⟨t5,r5,hRun5,hHalt5,hPc5,hClock5,hCount5,hSource5,hArena5,hSpare5,hTop5,hSpan5,
      hMonic5,hDegree5,hUnit5,hWords5,hMem5,hIndex5,hReal5⟩:=
    NLARootChildNormalization.normalizationProgram_correct radix (m-k) Go W hRadix q hq hdq hqRoots
      (by dsimp [A,innerSource] at hAW;omega) {r4 with pc:=0} rfl hCount4 hSource4
      (hArena4.trans hArena3) hWords4
  have hSpan5' : W+2*(m-k+1) ≤ Z := by simpa only [hArena5,Z,childArena,W] using hSpan5
  have hWZ : W ≤ Z := by omega
  have hKeep5 (i : ℕ) (hi : 3610 ≤ i) (hOut : i∉privateIndices) : r5.indices i=initial.indices i := by
    have hout : i∉NLARootChildNormalization.privateIndices := by
      intro h;exact hOut (List.mem_append_left _ h)
    exact (hIndex5 i hi hout).trans (hKeep4 i hi hOut)
  have hBase3 : r3.indices 33510=front :=
    (hIndex3 _ (by decide) (by decide)).trans
      ((assignment_frame _ (Or.inl rfl) _ _ (by decide) (by decide)).trans hBase1)
  have hBase4 : r4.indices 33510=front :=
    (assignment_frame _ (Or.inr (Or.inl rfl)) _ _ (by decide) (by decide)).trans hBase3
  have hBase5 : r5.indices 33510=front := (hIndex5 _ (by decide) (by decide)).trans hBase4
  have hInner5 : r5.indices 33511=A := (hIndex5 _ (by decide) (by decide)).trans hInner4
  let r6:=run finishAssignments {r5 with pc:=0}
  obtain ⟨hRun6,hHalt6,hPc6⟩:=program_correct finishAssignments {r5 with pc:=0} rfl
  have hMem6 : r6.memory=r5.memory := run_memory _ _
  have hReal6 : r6.registers=r5.registers := run_reals _ _
  obtain ⟨hOuter6,hChild6,hInner6,hTop6⟩:=finish_values {r5 with pc:=0}
  have hBase6 : r6.indices 33510=front :=
    (assignment_frame _ (Or.inr (Or.inr rfl)) _ _ (by decide) (by decide)).trans hBase5
  have hKeep6 (i : ℕ) (hi : 3610 ≤ i) (hOut : i∉privateIndices) : r6.indices i=initial.indices i := by
    have hout : i∉[33514,33511,33512,33513] := by
      simp only [privateIndices,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at hOut ⊢;tauto
    exact (assignment_frame _ (Or.inr (Or.inr rfl)) _ i hi hout).trans (hKeep5 i hi hOut)
  let r7:=NLARootFactorFrameWords.storedPair 8 33511 33512 {r6 with pc:=0}
  obtain ⟨hRun7,hHalt7⟩:=NLARootFactorFrameWords.storePair_execute 8 33511 33512 (by decide) (by decide) {r6 with pc:=0} rfl
  obtain ⟨hMem7,hIndex7,hReal7⟩:=NLARootFactorFrameWords.storePair_frames 8 33511 33512 {r6 with pc:=0}
  have hKeep7 (i : ℕ) (hi : 3610 ≤ i) (hOut : i∉privateIndices) : r7.indices i=initial.indices i := by
    have h16 : i≠33516 := by intro h;apply hOut;simp [privateIndices,h]
    have h17 : i≠33517 := by intro h;apply hOut;simp [privateIndices,h]
    exact (hIndex7 i h16 h17).trans (hKeep6 i hi hOut)
  have hFrameMem5 : ∀ x,x<A → r5.memory x=r1.memory x := by
    intro x hx
    exact (hMem5 x (Or.inl (by omega))).trans ((congrFun hMem4 x).trans
      ((hMem3 x (Or.inl hx)).trans (congrFun hMem2 x)))
  have hAbove7 : ∀ x,A ≤ x → r7.memory x=r5.memory x := by
    intro x hx
    have hx8 : x≠r6.indices 33510+8 := by rw [hBase6];dsimp [A,innerSource] at hx;omega
    have hx9 : x≠r6.indices 33510+8+1 := by rw [hBase6];dsimp [A,innerSource] at hx;omega
    exact (hMem7 x hx8 hx9).trans (congrFun hMem6 x)
  have hSaved6 : ∀ i<16,r6.memory (front+i)=
      ((returnWords m b source arena top phase B k 0 0 0 0 Fo Go tag).getD i 0:ℝ) := by
    intro i hi;rw [congrFun hMem6 (front+i),hFrameMem5 _ (by dsimp [A,innerSource];omega)]
    simpa only [NLARootFactorReturn.initial_frame_words] using hSaved1 i hi
  have hSaved7:=NLARootFactorSavedWords.store_normalized_sources m b source arena top phase B k Fo Go tag front A W
    {r6 with pc:=0} hBase6 (hInner6.trans hInner5) (hOuter6.trans hSource5) hSaved6
  let ticks:=79+1+(4+1+(t3+1+(4+1+(t5+1+(3+1+(8+1+0))))))
  have hTrace : ChainExecution (sources radix) initial ticks r7 :=
    ChainExecution.cons _ _ _ _ _ _ _ hRun1 hHalt1
    (ChainExecution.cons _ _ _ _ _ _ _ hRun2 hHalt2
    (ChainExecution.cons _ _ _ _ _ _ _ hRun3 hHalt3
    (ChainExecution.cons _ _ _ _ _ _ _ hRun4 hHalt4
    (ChainExecution.cons _ _ _ _ _ _ _ hRun5 hHalt5
    (ChainExecution.cons _ _ _ _ _ _ _ hRun6 hHalt6
    (ChainExecution.cons _ _ _ _ _ _ _ hRun7 hHalt7 (ChainExecution.nil r7)))))))
  let final : MachineState:={r7 with pc:=size radix}
  have hInitial : {initial with pc:=0}=initial := by rw [←hpc]
  have hAll : execute (normalizationProgram radix) ticks initial=some final := by
    have h:=chainExecution_compile hTrace [] [.halt] (size radix)
    simpa [normalizationProgram,sources,hInitial,final] using h
  have hTopFinal : r7.indices 5=front+18 := (hIndex7 5 (by decide) (by decide)).trans
    (hTop6.trans (hTop5.trans (hTop4.trans (hTop3.trans (hTop2.trans hTop1)))))
  have hCacheFinal : ParentCache m b source arena top phase final := by
    rcases hCache with ⟨hM,hb,hs,ha,ht,hp,hz⟩
    exact ⟨(hKeep7 _ (by decide) (by decide)).trans hM,
      (hKeep7 _ (by decide) (by decide)).trans hb,(hKeep7 _ (by decide) (by decide)).trans hs,
      (hKeep7 _ (by decide) (by decide)).trans ha,(hKeep7 _ (by decide) (by decide)).trans ht,
      (hKeep7 _ (by decide) (by decide)).trans hp,(hKeep7 _ (by decide) (by decide)).trans hz⟩
  refine ⟨ticks,final,hAll,program_halted radix final rfl,rfl,?_,?_⟩
  · dsimp [ticks,clock];omega
  · refine {
      inner_pointer := (hIndex7 33511 (by decide) (by decide)).trans (hInner6.trans hInner5)
      outer_pointer := (hIndex7 33512 (by decide) (by decide)).trans (hOuter6.trans hSource5)
      arena_pointer := (hIndex7 33513 (by decide) (by decide)).trans (hChild6.trans hArena5)
      stack_pointer := hTopFinal
      frame_pointer := (hIndex7 33510 (by decide) (by decide)).trans hBase6
      inner_monic := hMonic3,inner_degree := hDegree3,inner_unit := hUnit3
      outer_monic := hMonic5,outer_degree := hDegree5,outer_unit := hUnit5
      inner_words := ?_,outer_words := ?_,inner_end := by exact hSpan3'.trans hWZ
      outer_end := hSpan5',saved_words := hSaved7,saved_centre_re := ?_,saved_centre_im := ?_
      parent_cache := hCacheFinal
      precision_cache := (hKeep7 33309 (by decide) (by decide)).trans hB
      count_cache := (hKeep7 32009 (by decide) (by decide)).trans hK
      tag_cache := (hKeep7 32011 (by decide) (by decide)).trans hTag
      inner_source_cache := (hKeep7 32040 (by decide) (by decide)).trans hFo
      outer_source_cache := (hKeep7 32041 (by decide) (by decide)).trans hGo
      memory_prefix := ?_,index_frame := hKeep7,high_indices := ?_,real_frame := ?_ }
    · intro i hi
      change readComplex r7.memory A i=_
      rw [read_after r7.memory r5.memory A A i hAbove7 (le_refl _)]
      have hpre : ∀ x,x<W → r5.memory x=r3.memory x := fun x hx=>
        (hMem5 x (Or.inl hx)).trans (congrFun hMem4 x)
      rw [read_before r5.memory r3.memory W A (k+1) i hpre hSpan3' hi]
      exact hWords3 i hi
    · intro i hi
      change readComplex r7.memory W i=_
      rw [read_after r7.memory r5.memory A W i hAbove7 hAW]
      exact hWords5 i hi
    · change r7.memory (front+16)=_
      have h:=NLARootFactorFrameWords.storePair_preserves_other_frame_words 8 33511 33512 front {r6 with pc:=0} hBase6 16 (by decide) (by decide)
      exact h.trans ((congrFun hMem6 _).trans ((hFrameMem5 _ (by dsimp [A,innerSource];omega)).trans hCRe1))
    · change r7.memory (front+17)=_
      have h:=NLARootFactorFrameWords.storePair_preserves_other_frame_words 8 33511 33512 front {r6 with pc:=0} hBase6 17 (by decide) (by decide)
      exact h.trans ((congrFun hMem6 _).trans ((hFrameMem5 _ (by dsimp [A,innerSource];omega)).trans hCIm1))
    · intro x hx
      exact (hMem7 x (by rw [hBase6];omega) (by rw [hBase6];omega)).trans
        ((congrFun hMem6 x).trans ((hFrameMem5 x (by dsimp [A,innerSource];omega)).trans (hMem1 x (Or.inl hx))))
    · intro i hi;apply hKeep7 i (by omega)
      simp only [privateIndices,NLARootChildNormalization.privateIndices,NLARootCirclePreparationData.indexScratch,
        List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
      omega
    · intro i hi
      exact (hReal7 i (by omega)).trans ((congrFun hReal6 i).trans ((hReal5 i hi).trans
        ((congrFun hReal4 i).trans ((hReal3 i hi).trans ((congrFun hReal2 i).trans (hReal1 i hi))))))

theorem Output.pc_transfer {radix m b source arena top phase B k Fo Go tag front : ℕ}
    {p q : ℂ[X]} {initial final : MachineState}
    (O : Output radix m b source arena top phase B k Fo Go tag front p q initial final) (i j : ℕ) :
    Output radix m b source arena top phase B k Fo Go tag front p q {initial with pc:=i} {final with pc:=j} := by
  cases O
  constructor <;> assumption

theorem normalizationProgram_in_caller (radix m b source arena top phase B k Fo Go tag front : ℕ)
    (hRadix : 2 ≤ radix) (hk : k ≤ m)
    (p q : ℂ[X]) (hp : p.Monic) (hdp : p.natDegree=k)
    (hq : q.Monic) (hdq : q.natDegree=m-k)
    (hpRoots : ∀ z,p.IsRoot z → ‖z‖ ≤ 2) (hqRoots : ∀ z,q.IsRoot z → ‖z‖ ≤ 2)
    (hFoEnd : Fo+2*(k+1) ≤ front) (hGoEnd : Go+2*(m-k+1) ≤ front)
    (before suffix : Program) (stop : Instruction) (initial : MachineState) (hpc : initial.pc=before.length)
    (hCache : ParentCache m b source arena top phase initial) (hB : initial.indices 33309=B)
    (hK : initial.indices 32009=k) (hFo : initial.indices 32040=Fo)
    (hGo : initial.indices 32041=Go) (hTag : initial.indices 32011=tag)
    (hFront : initial.indices 32044=front)
    (hPWords : ∀ i<k+1,readComplex initial.memory Fo i=p.coeff i)
    (hQWords : ∀ i<m-k+1,readComplex initial.memory Go i=q.coeff i) :
    ∃ ticks final,execute (embedProgram before (normalizationProgram radix) suffix stop) ticks initial=some final ∧
      (embedProgram before (normalizationProgram radix) suffix stop)[final.pc]?=some stop ∧
      ticks ≤ clock radix m k ∧ Output radix m b source arena top phase B k Fo Go tag front p q initial final := by
  obtain ⟨t,u,hRun,hHalt,hPc,hClock,O⟩:=normalizationProgram_correct radix m b source arena top phase B k Fo Go tag front
    hRadix hk p q hp hdp hq hdq hpRoots hqRoots hFoEnd hGoEnd {initial with pc:=0} rfl
    hCache hB hK hFo hGo hTag hFront hPWords hQWords
  have h:=embedProgram_execute before (normalizationProgram radix) suffix stop t {initial with pc:=0} u hRun
  have hStart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length}=initial
    rw [←hpc]
  rw [hStart] at h
  refine ⟨t,relocateState before.length u,h,embedProgram_halt_target before _ suffix stop u hHalt,hClock,?_⟩
  simpa only [relocateState] using O.pc_transfer initial.pc (before.length+u.pc)

end NLARootFactorNormalization
end
