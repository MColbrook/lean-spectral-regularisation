module

public import SpectralRegularisation.Implementation.BrentKungPencilReductionDivisionCallWork

@[expose] public section
noncomputable section
namespace NLABrentKungPencilReductionGcdPrefix
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
  NLABrentKungPencilReductionProgram NLABrentKungPencilReductionSetup
  NLABrentKungPencilReductionGcdCall

/-- The charged original-input prefix computes and caches the actual monic gcd.
The input polynomials and ordinary source words are preserved. -/
theorem gcd_prefix (power n psrc qsrc B : ℕ) (hPower : 0<power)
 (p q : Polynomial ℂ) (hp : p.Monic) (hDegree : p.natDegree=n)
 (hq : q.degree<((n+1:ℕ):WithBot ℕ)) (hOrder : q.natDegree≤p.natDegree)
 (initial : MachineState) (hpc : initial.pc=0) (hInputs : Inputs n psrc qsrc B initial)
 (hPBefore : psrc+2*(n+1)≤B) (hQBefore : qsrc+2*(n+1)≤B)
 (hPW : ∀ i<n+1,readComplex initial.memory psrc i=p.coeff i)
 (hQW : ∀ i<n+1,readComplex initial.memory qsrc i=q.coeff i) :
 ∃ ticks final,execute (reductionProgram power) ticks initial=some final ∧
 final.pc=address power 3 ∧ Inputs n psrc qsrc B final ∧ final.indices 33120=n+1 ∧
 final.indices 33100=(gcd p q).natDegree+1 ∧ final.indices 33109=(gcd p q).natDegree ∧
 (gcd p q).Monic ∧
 (∀ i<(gcd p q).natDegree+1,readComplex final.memory (final.indices 33101) i=(gcd p q).coeff i) ∧
 final.indices 33101+2*((gcd p q).natDegree+1)≤final.indices 33110 ∧ B≤final.indices 33101 ∧
 final.indices 1041=n+1 ∧ final.indices 1045=(gcd p q).natDegree+1 ∧
 final.indices 1040=psrc ∧ final.indices 1044=final.indices 33101 ∧ final.indices 1047=final.indices 33110 ∧
 (∀ x,x<B ∨ final.indices 33110≤x → final.memory x=initial.memory x) ∧
 (∀ r,33200≤r → final.indices r=initial.indices r) ∧
 (∀ r,70≤r → final.registers r=initial.registers r) ∧
 (ticks:ℝ)≤(gcdAssignments.length+1:ℕ)+gcdClock power n+1+(numeratorAssignments.length+1:ℕ) := by
 let ready:=prepared power 0 1 gcdAssignments initial
 have hReadyRun:=setup_execution power 0 1 gcdAssignments (by decide) rfl initial
   (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
 obtain ⟨hCount,hN,hM,hP,hQ,hB⟩:=gcd_values power n psrc qsrc B initial hInputs
 have hReadyMem : ready.memory=initial.memory:=prepared_memory _ _ _ _ _
 obtain ⟨tg,g,hGRun,hGpc,hGCount,hGDegree,hGWords,hMonic,hSpan,hLower,hGMem,hGIdx,hGReal,hGClock⟩:=
   gcd_trace power n psrc qsrc B hPower p q hp hDegree hq hOrder ready rfl
     hN hM hP hQ hB hPBefore hQBefore
     (by simpa only [hReadyMem] using hPW) (by simpa only [hReadyMem] using hQW)
 have hCountG : g.indices 33120=n+1 := (hGIdx _ (by decide)).trans hCount
 have hInputsReady : Inputs n psrc qsrc B ready := inputs_of_frame _ _ _ _ _ _ hInputs
   (fun r lo hi=>prepared_index _ _ _ _ _ _ (by simp [gcdAssignments,destination];omega))
 have hInputsG : Inputs n psrc qsrc B g := inputs_of_frame _ _ _ _ _ _ hInputsReady
   (fun r lo hi=>hGIdx r (by omega))
 let final:=prepared power 2 3 numeratorAssignments g
 have hNumRun:=setup_execution power 2 3 numeratorAssignments (by decide) rfl g hGpc
 have hNumMem : final.memory=g.memory:=prepared_memory _ _ _ _ _
 obtain ⟨h0,h15,h1,h18,h1041,h1045,h1040,h1044,h1047⟩:=numeratorAssignments_values power g
 have hBase : final.indices 33101=g.indices 15 := h15
 have hFront : final.indices 33110=g.indices 18 := h18
 have hInputsFinal : Inputs n psrc qsrc B final := inputs_of_frame _ _ _ _ _ _ hInputsG
   (fun r lo hi=>prepared_index _ _ _ _ _ _ (by simp [numeratorAssignments,destination];omega))
 have hCountFinal : final.indices 33120=n+1 :=
   (prepared_index _ _ _ _ _ _ (by simp [numeratorAssignments,destination])).trans hCountG
 refine ⟨(gcdAssignments.length+1)+tg+(numeratorAssignments.length+1),final,?_,rfl,hInputsFinal,hCountFinal,
   h0.trans hGCount,h1.trans hGDegree,hMonic,?_,?_,?_,h1041.trans hCountG,h1045.trans hGCount,
   h1040.trans hInputsG.pSource,h1044.trans h15.symm,h1047.trans h18.symm,?_,?_,?_,?_⟩
 · rw [execute_add,execute_add,hReadyRun,Option.bind_some,hGRun,Option.bind_some,hNumRun]
 · intro i hi;simpa only [hNumMem,hBase] using hGWords i hi
 · simpa only [hBase,hFront] using hSpan
 · simpa only [hBase] using hLower
 · intro x hx
   rw [hNumMem,hGMem x (by simpa only [hFront] using hx),hReadyMem]
 · intro r hr
   exact (prepared_index _ _ _ _ _ _ (by simp [numeratorAssignments,destination];omega)).trans
     ((hGIdx r (by omega)).trans (prepared_index _ _ _ _ _ _ (by simp [gcdAssignments,destination];omega)))
 · intro r hr
   exact (congrFun (prepared_registers power 2 3 numeratorAssignments g) r).trans
     ((hGReal r hr).trans (congrFun (prepared_registers power 0 1 gcdAssignments initial) r))
 · push_cast;linarith

end NLABrentKungPencilReductionGcdPrefix
