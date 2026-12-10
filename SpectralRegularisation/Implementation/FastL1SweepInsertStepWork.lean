module

public import SpectralRegularisation.Implementation.FastL1SweepParamsWork
public import SpectralRegularisation.Implementation.FastL1SweepArenaFrameWork

@[expose] public section

/-! One successful executed insertion in the two-counter sweep. The
corresponding Y rank is derived from the generated/sorted source model;
it is never passed to the program or decoded during the tree descent. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepInsertStep
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory NLAFastL1TreeNodes
  NLAFastL1TreeMeaning NLAFastL1GeneratedPointMath NLAFastL1SweepCandidates NLAFastL1SweepOutputMath
  NLAFastL1SweepPrefixMath NLAFastL1SweepSourceModel NLAFastL1SweepProgram NLAFastL1SweepRoute
  NLAFastL1SweepLoad NLAFastL1SweepLoadMeaning NLAFastL1SweepData NLAFastL1SweepParams NLAFastL1SweepArenaFrame

theorem insert_step (n xBase outBase treeBase D source i k : ℕ) (original : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ) (baseline : ℕ → ℝ) (s : MachineState)
    (hModel : Model n source original sx sy xs ys xLabels yLabels) (hp : s.pc=14)
    (h : Inner n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k s)
    (hSize : n ≤ 2^D) (hk : k<n)
    (hNext : key (xs.getD k defaultRecord) ≤ key (xs.getD i defaultRecord))
    (hSepX : xBase+3*n ≤ treeBase ∨ treeBase+9*(2*2^D-1) ≤ xBase)
    (hSepOut : outBase+n ≤ treeBase ∨ treeBase+9*(2*2^D-1) ≤ outBase) :
    ∃ ticks final,execute sweepProgram ticks s=some final ∧ final.pc=14 ∧
      Inner n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i (k+1) final ∧
      (∀ a,a<treeBase ∨ treeBase+9*(2*2^D-1) ≤ a → final.memory a=s.memory a) ∧ ticks ≤ 44*D+44 := by
  let f:=score original source sx sy
  let a : MachineState:={s with pc:=15}
  let b:=nextReady a
  let c : MachineState:={b with pc:=17}
  let d:=insertReady c
  have hGuard : s.indices 114704<s.indices 114700:=by
    rw [h.shared.insert_position,h.shared.params.inputs.count]
    exact hk
  have hFirst : execute sweepProgram 1 s=some a:=by
    simpa only [a,if_pos hGuard] using inner_guard s hp
  have hRead:=next_read_execute a rfl
  have hValidX : k<xs.length:=by rw [hModel.x_length];exact hk
  have hBKey : b.registers 0=key (xs.getD k defaultRecord):=
    next_ready_value a xBase k xs defaultRecord hValidX h.shared.read_x h.shared.insert_pointer
  have hThreshold : b.registers 18=key (xs.getD i defaultRecord):=by
    simpa [b,nextReady,a] using h.threshold
  have hNo : ¬b.registers 18<b.registers 0:=by rw [hThreshold,hBKey];exact not_lt_of_ge hNext
  have hBranch : execute sweepProgram 1 b=some c:=by
    simpa only [c,if_neg hNo] using key_guard b rfl
  have hLoad:=insert_load_execute c rfl (by simpa [c,b,nextReady,a] using h.shared.params.one)
  have hPre : execute sweepProgram 9 s=some d:=by
    rw [show 9=1+(1+(1+6)) by omega,execute_add,hFirst,Option.bind_some,execute_add,hRead,
      Option.bind_some,execute_add,hBranch,Option.bind_some]
    exact hLoad
  have hDP:=params_execute h.shared.params hPre
  obtain ⟨hLabelD,hValueD,hKeyD,hKeepThreshold,hKeepScore⟩:=insert_ready_values c xBase k xs defaultRecord
    hValidX h.shared.read_x (by simpa [c,b,nextReady,a] using h.shared.insert_pointer) hBKey
  obtain ⟨g,hG,hLabel,hYKey⟩:=insertion_lookup n source original sx sy xs ys xLabels yLabels hModel k hValidX
  have hLD : d.registers 7=(yLabels g:ℝ):=by
    rw [hLabelD,hModel.x_scene.label_word k hValidX,hLabel]
  have hVD : d.registers 6=f (yLabels g):=by
    rw [hLabel]
    exact hValueD.trans (x_value n source original sx sy xs ys xLabels yLabels hModel k hValidX)
  have hKD : d.registers 14=key (ys.getD g defaultRecord):=by
    rw [hKeyD]
    have hZero : c.registers 23=0:=by simpa [c,b,nextReady,a] using h.shared.params.real_zero
    rw [hZero,zero_sub]
    exact hYKey.symm
  have hFullD : Full D ys.length treeBase yLabels f (inserted xLabels k) d.memory:=by
    rw [hModel.y_length]
    exact h.shared.tree
  obtain ⟨tu,e,hUpdate,hFetch,hBE,hFE,hFoot,hIN,hRN,hSix,hSeven,ht⟩:=
    NLAFastL1TreeOperationCaller.insert_in_caller sweepHeader
      (insertReturn++queryLoad++prefixCode++decodeHeader++decoderCode++finishCode)
      (.indexAdd 114704 114704 114711 83) D treeBase g ys yLabels f (inserted xLabels k) d
      (by simp [d,insertReady,header_length]) hModel.y_scene (by rw [hModel.y_length];exact hSize) hG
      hDP.inputs.insert_base hDP.inputs.insert_limit hVD hLD hKD h.shared.boundaries hFullD
  rw [←insert_embed] at hUpdate hFetch
  have hEP:=params_execute hDP hUpdate
  have hReturn:=insert_return e hFetch hEP.one hEP.three
  let final:=afterInsert e
  have hAll : execute sweepProgram (9+tu+2) s=some final:=by
    rw [show 9+tu+2=9+(tu+2) by omega,execute_add,hPre,Option.bind_some,execute_add,hUpdate,Option.bind_some]
    exact hReturn
  have hCounter (r : ℕ) (hr : r=114703 ∨ r=114704 ∨ r=114705 ∨ r=114706) : e.indices r=s.indices r:=by
    have hD : d.indices r=s.indices r:=by
      rcases hr with rfl|rfl|rfl|rfl <;> simp [d,insertReady,c,b,nextReady,a]
    have hHigh : 114514 ≤ r:=by rcases hr with rfl|rfl|rfl|rfl <;> omega
    exact (hIN r (by omega)).trans hD
  have hOutside : ∀ a,a<treeBase ∨ treeBase+9*(2*2^D-1) ≤ a → final.memory a=s.memory a:=by
    intro a ha
    exact hFoot a ha
  have hReadFinal : ReadsRows final.memory xBase xs:=NLAFastL1RecordReadAt.readsRows_frame s.memory final.memory xBase xs
    h.shared.read_x (fun a ha=>hOutside (xBase+a) (by rw [hModel.x_length] at ha;omega))
  have hOutputsFinal : Processed n i outBase xLabels f baseline (candidates n source original sx sy) final.memory:=
    outputs_frame n i outBase xLabels f baseline _ s.memory final.memory h.shared.outputs
      (fun q hq=>hOutside (outBase+q) (by omega))
  have hFullFinal : Full D n treeBase yLabels f (inserted xLabels (k+1)) final.memory:=by
    rw [inserted_succ]
    simpa only [final,afterInsert,hModel.y_length,hLabel] using hFE
  have hShared : Shared n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i (k+1) final:=by
    refine {
      params:=params_execute h.shared.params hAll
      query_position:=?_
      insert_position:=?_
      query_pointer:=?_
      insert_pointer:=?_
      query_bound:=h.shared.query_bound
      insert_bound:=by omega
      read_x:=hReadFinal
      boundaries:=hBE
      tree:=hFullFinal
      outputs:=hOutputsFinal}
    · simp [final,afterInsert,hCounter 114703 (Or.inl rfl),h.shared.query_position]
    · simp [final,afterInsert,hCounter 114704 (Or.inr (Or.inl rfl)),h.shared.insert_position]
    · simp [final,afterInsert,hCounter 114705 (Or.inr (Or.inr (Or.inl rfl))),h.shared.query_pointer]
    · simp [final,afterInsert,hCounter 114706 (Or.inr (Or.inr (Or.inr rfl))),h.shared.insert_pointer,
        Nat.mul_add,Nat.add_assoc]
  have hThresholdFinal : final.registers 18=key (xs.getD i defaultRecord):=by
    exact (hRN 18 (by omega)).trans (by simpa [d,insertReady,c,b,nextReady,a] using h.threshold)
  have hScoreFinal : final.registers 19=f (xLabels i):=by
    exact (hRN 19 (by omega)).trans (by simpa [d,insertReady,c,b,nextReady,a] using h.query_score)
  exact ⟨9+tu+2,final,hAll,rfl,⟨hShared,h.query_valid,hThresholdFinal,hScoreFinal,
    included_insert xs _ k h.included hNext⟩,hOutside,by omega⟩

end NLAFastL1SweepInsertStep
end
