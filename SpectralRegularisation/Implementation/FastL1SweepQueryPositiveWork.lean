module

public import SpectralRegularisation.Implementation.FastL1SweepQueryEmptyWork

@[expose] public section

/-! Successful flagged query: subtract the original query score, decode
its original label once by the attributed checked doubling/bit decoder,
update exactly that output word, and advance. All work is executed and
bounded; low Nat0..4 effects are exposed by the whole sweep audit. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepQueryPositive
open DeterministicSpectralRegularisation NLANaturalDecoder NLAFastL1Record NLAFastL1TreeNodes
  NLAFastL1GeneratedPointMath NLAFastL1SweepCandidates NLAFastL1SweepOutputMath
  NLAFastL1SweepSourceModel NLAFastL1SweepProgram NLAFastL1SweepRoute NLAFastL1SweepData
  NLAFastL1SweepParams NLAFastL1SweepFinish NLAFastL1SweepQueryEmpty

theorem positive_query_tail (n xBase outBase treeBase D source i k j : ℕ) (original : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ) (baseline : ℕ → ℝ) (s : MachineState)
    (hModel : Model n source original sx sy xs ys xLabels yLabels)
    (h : Inner n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k s)
    (hFetch : sweepProgram[s.pc]?=some (.branchLT 23 12 151 175)) (hFlag : s.registers 12=1)
    (hMember : j∈candidates n source original sx sy (xLabels i))
    (hValue : s.registers 13=score original source sx sy j)
    (hMinimum : ∀ t∈candidates n source original sx sy (xLabels i),score original source sx sy j ≤ score original source sx sy t)
    (hLabel : s.registers 7=(xLabels i:ℝ)) (hSize : n ≤ 2^D)
    (hSepX : outBase+n ≤ xBase ∨ xBase+3*n ≤ outBase)
    (hSepTree : outBase+n ≤ treeBase ∨ treeBase+9*(2*2^D-1) ≤ outBase) :
    ∃ ticks final,execute sweepProgram ticks s=some final ∧ final.pc=9 ∧
      Outer n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline (i+1) k final ∧
      (∀ a,a<outBase ∨ outBase+n ≤ a → final.memory a=s.memory a) ∧ ticks ≤ 11*D+18 := by
  let q:=xLabels i
  let f:=score original source sx sy
  let a : MachineState:={s with pc:=151}
  let d:=decodeReady a
  obtain ⟨hBound,hFresh,hOld⟩:=current_pending n xBase outBase treeBase D source i k original sx sy xs ys xLabels yLabels baseline s hModel h
  have hCondition : s.registers 23<s.registers 12:=by simp [h.shared.params.real_zero,hFlag]
  have hBranch : execute sweepProgram 1 s=some a:=by
    simpa only [a,if_pos hCondition] using prefix_return s hFetch
  have hPre : execute sweepProgram 3 s=some d:=by
    rw [show 3=1+2 by omega,execute_add,hBranch,Option.bind_some]
    exact decode_prepare a rfl
  have hDP:=params_execute h.shared.params hPre
  have hInput : d.registers 0=(q:ℝ):=by simpa [d,decodeReady,a,q] using hLabel
  have hDelta : d.registers 13=f j-f q:=by simp [d,decodeReady,a,q,f,hValue,h.query_score]
  let before:=sweepHeader++insertCode++insertReturn++queryLoad++prefixCode++decodeHeader
  obtain ⟨td,e,hDecode,hFetchD,hpcE,htD,hDecoded,hZeroIndex,hZeroReal,hOneReal,hMemD,hIN,hRN⟩:=
    decoderProgram_in_caller before finishCode (.indexAdd 114707 114702 1 172) q d
      (by simp [before,d,decodeReady,header_length,insertCode_length,insertReturn_length,queryLoad_length,
        prefixCode_length,decodeHeader_length]) hInput
  change execute (embedProgram (sweepHeader++insertCode++insertReturn++queryLoad++prefixCode++decodeHeader)
    decoderProgram finishCode (.indexAdd 114707 114702 1 172)) td d=some e at hDecode
  change (embedProgram (sweepHeader++insertCode++insertReturn++queryLoad++prefixCode++decodeHeader)
    decoderProgram finishCode (.indexAdd 114707 114702 1 172))[e.pc]?=some (.indexAdd 114707 114702 1 172) at hFetchD
  rw [←decoder_embed] at hDecode hFetchD
  have hEP:=params_execute hDP hDecode
  let w:=gapReady e
  have hReturn:=decoder_return e hFetchD
  have hAddress : w.indices 114707=outBase+q:=by simp [w,gapReady,hEP.inputs.out_base,hDecoded]
  have hMemE : e.memory=s.memory:=hMemD
  have hMemW : w.memory=s.memory:=hMemE
  have hDeltaE : e.registers 13=f j-f q:=(hRN 13 (by omega)).trans hDelta
  have hDeltaW : w.registers 13=f j-f q:=hDeltaE
  have hAllW : execute sweepProgram (3+td+1) s=some w:=by
    rw [show 3+td+1=3+(td+1) by omega,execute_add,hPre,Option.bind_some,execute_add,hDecode,Option.bind_some]
    exact hReturn
  have hWP:=params_execute h.shared.params hAllW
  obtain ⟨tg,hWrite,htG⟩:=NLAFastL1SweepGapWrite.update_execute w rfl
  let z:=NLAFastL1SweepGapWrite.output w
  let final:=afterQuery z
  have hAdvance:=query_advance z rfl hWP.one hWP.three
  have hAll : execute sweepProgram (3+td+1+tg+2) s=some final:=by
    rw [show 3+td+1+tg+2=3+(td+(1+(tg+2))) by omega,execute_add,hPre,Option.bind_some,
      execute_add,hDecode,Option.bind_some,execute_add,hReturn,Option.bind_some,execute_add,hWrite,Option.bind_some]
    exact hAdvance
  have hMemory : final.memory=Function.update s.memory (outBase+q) (min (baseline q) (f j-f q)):=by
    simp only [final,afterQuery,z,NLAFastL1SweepGapWrite.output,NLAFastL1SweepGapWrite.putMinimum]
    rw [hAddress,hMemW,hDeltaW,hOld]
  have hCounter (r : ℕ) (hr : r=114703 ∨ r=114704 ∨ r=114705 ∨ r=114706) : e.indices r=s.indices r:=by
    have hHigh : 5 ≤ r:=by rcases hr with rfl|rfl|rfl|rfl <;> omega
    exact hIN r hHigh
  have hOuter:=finish_outer n xBase outBase treeBase D source i k original sx sy xs ys xLabels yLabels baseline s final
    (3+td+1+tg+2) (min (baseline q) (f j-f q)) hModel h hAll
    (by simp [final,afterQuery,z,NLAFastL1SweepGapWrite.output,w,gapReady,
      hCounter 114703 (Or.inl rfl),h.shared.query_position])
    (by simp [final,afterQuery,z,NLAFastL1SweepGapWrite.output,w,gapReady,
      hCounter 114704 (Or.inr (Or.inl rfl)),h.shared.insert_position])
    (by simp [final,afterQuery,z,NLAFastL1SweepGapWrite.output,w,gapReady,
      hCounter 114705 (Or.inr (Or.inr (Or.inl rfl))),h.shared.query_pointer,Nat.mul_add,Nat.add_assoc])
    (by simp [final,afterQuery,z,NLAFastL1SweepGapWrite.output,w,gapReady,
      hCounter 114706 (Or.inr (Or.inr (Or.inr rfl))),h.shared.insert_pointer])
    hMemory (minimum_result f baseline _ q j hMember hMinimum) hSepX hSepTree
  have hLog : Nat.clog 2 (q+1) ≤ D:=
    (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (by dsimp only [q];omega)
  refine ⟨3+td+1+tg+2,final,hAll,rfl,hOuter,?_,by omega⟩
  intro addr ha
  rw [hMemory,Function.update_of_ne (by dsimp only [q];omega : addr≠outBase+q)]

end NLAFastL1SweepQueryPositive
end
