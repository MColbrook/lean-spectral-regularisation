module

public import SpectralRegularisation.Implementation.PolynomialFullGcdApplyProgramWork

@[expose] public section

/-! Actual two-polynomial degree discovery and publication in the outer
round. Both arrays are read without modifying memory. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialFullGcdApplyTail
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAPolynomialFullGcdApplyProgram
open NLAResultantScalarFactorMachine (word)
attribute [local irreducible] run

theorem tailProgram_correct (K cbase dbase finish matrix t : ℕ) (C D : Polynomial ℂ)
    (hc : C.degree < (K : WithBot ℕ)) (hd : D.degree < (K : WithBot ℕ))
    (hC : C ≠ 0) (hOrder : D.natDegree ≤ C.natDegree)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hCount : initial.indices 1519 = K) (hCB : initial.indices 1517 = cbase)
    (hDB : initial.indices 1518 = dbase) (hEnd : initial.indices 1601 = finish)
    (hMatrix : initial.indices 12012 = matrix) (hT : initial.indices 12013 = t)
    (hCWords : ∀ i < K,readComplex initial.memory cbase i = C.coeff i)
    (hDWords : ∀ i < K,readComplex initial.memory dbase i = D.coeff i) :
    ∃ ticks final,execute tailProgram ticks initial = some final ∧ Halted tailProgram final ∧
      final.indices 0 = C.natDegree+1 ∧ final.indices 1 = (if D = 0 then 0 else D.natDegree+1) ∧
      final.indices 0 ≤ K ∧ final.indices 1 ≤ K ∧ final.indices 1 ≤ final.indices 0 ∧
      final.indices 15 = cbase ∧ final.indices 16 = dbase ∧ final.indices 17 = finish ∧
      final.indices 18 = matrix ∧ final.indices 19 = t ∧
      word final 34 35 = C.leadingCoeff ∧ word final 38 39 = D.leadingCoeff ∧
      final.memory = initial.memory ∧
      (∀ i,12020 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i,40 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ 24*K+93 := by
  let ready := run scanAssignments initial
  obtain ⟨zeroR,countR,secondR,cR,dR,baseR⟩ := scan_values initial
  have nReady : ready.indices 1500 = K := countR.trans hCount
  have mReady : ready.indices 1501 = K := secondR.trans hCount
  have cReady : ready.indices 1502 = cbase := cR.trans hCB
  have dReady : ready.indices 1503 = dbase := dR.trans hDB
  have arenaReady : ready.indices 1600 = 0 := baseR
  have memReady : ready.memory = initial.memory := run_memory _ _
  obtain ⟨ts,v,es,hs,_,nf,ng,bf,bg,order,ptrF,ptrG,_,_,_,_,leadingF,_,leadingG,memS,ixS,regS,costS⟩ :=
    NLAPolynomialHalfGcdNodeStart.startProgram_correct K K C D hc hd hC hOrder {ready with pc := 0} rfl
      nReady mReady (by simpa only [arenaReady,cReady,zero_add,memReady] using hCWords)
      (by simpa only [arenaReady,dReady,zero_add,memReady] using hDWords)
  have preserved (i : ℕ) (hi : 1531 ≤ i) (h50 : i ≠ 1550) (h51 : i ≠ 1551)
      (h0 : i ≠ 1600) (hz : i ≠ 12010) : v.indices i = initial.indices i :=
    (ixS i hi h50 h51).trans (scan_frame initial i hi h0 hz)
  have zeroV : v.indices 12010 = 0 := (ixS _ (by decide) (by decide) (by decide)).trans zeroR
  let result := run outputAssignments {v with pc := 0}
  obtain ⟨nO,mO,cO,dO,endO,matO,tO⟩ := output_values {v with pc := 0} zeroV
  obtain ⟨eo,ho,_⟩ := program_correct outputAssignments {v with pc := 0} rfl
  have inner := sequence_execute NLAPolynomialHalfGcdNodeStart.startProgram (program outputAssignments)
    ts 7 {ready with pc := 0} v result es hs eo ho
  obtain ⟨er,hr,_⟩ := program_correct scanAssignments initial hpc
  have all := sequence_execute (program scanAssignments)
    (sequence NLAPolynomialHalfGcdNodeStart.startProgram (program outputAssignments))
    6 (ts+1+7) initial ready (relocateState NLAPolynomialHalfGcdNodeStart.startProgram.length result) er hr inner.1 inner.2
  refine ⟨6+1+(ts+1+7),_,all.1,all.2,nO.trans nf,mO.trans ng,?_,?_,?_,
    cO.trans (ptrF.trans cReady),dO.trans (ptrG.trans dReady),?_,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · change result.indices 0 ≤ K
    rw [nO]
    exact bf
  · change result.indices 1 ≤ K
    rw [mO]
    exact bg
  · change result.indices 1 ≤ result.indices 0
    rw [nO,mO]
    exact order
  · exact endO.trans ((preserved _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hEnd)
  · exact matO.trans ((preserved _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hMatrix)
  · exact tO.trans ((preserved _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hT)
  · simpa only [word,relocateState,result,run_reals] using leadingF
  · simpa only [word,relocateState,result,run_reals] using leadingG
  · change result.memory = initial.memory
    exact (run_memory outputAssignments {v with pc := 0}).trans (memS.trans memReady)
  · intro i hi
    exact (output_frame {v with pc := 0} i (by omega)).trans
      (preserved i (by omega) (by omega) (by omega) (by omega) (by omega))
  · intro i hi
    change result.registers i = initial.registers i
    rw [show result.registers = v.registers from run_reals _ _,regS i hi]
    exact congrFun (run_reals scanAssignments initial) i

end NLAPolynomialFullGcdApplyTail
end
