module

public import SpectralRegularisation.Implementation.DiscriminantPadFinishWork
public import SpectralRegularisation.Implementation.DiscriminantPadAlgebraWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLADiscriminantPadSuffix
open DeterministicSpectralRegularisation NLANaturalIndexCode NLADiscriminantPhaseLayout NLAPolynomialDegree
open NLADiscriminantPadProgram NLADiscriminantPadMetadata NLADiscriminantPadFinish

theorem suffix_correct (layout : Layout) (n K gs F : ℕ) (hKpos : 0<K) (g : Polynomial ℂ)
    (hDegree : g.degree<(K:WithBot ℕ)) (hSharp : g.natDegree ≤ 2*n-2) (hBefore : gs+2*K ≤ F)
    (s : MachineState) (hf : (paddedKernel layout)[s.pc]?=some (kernelStop layout))
    (hn : s.indices 40500=n) (hK : s.indices 0=K) (hGS : s.indices 16=gs) (hF : s.indices 17=F)
    (hWords : ∀ i<K,readComplex s.memory gs i=g.coeff i) :
    ∃ ticks f,execute (paddedKernel layout) ticks s=some f ∧ Halted (paddedKernel layout) f ∧
      f.pc=layout.size+57 ∧ ticks ≤ 19*(2*n+1)+44 ∧
      f.indices 0=2*n+1 ∧ f.indices 16=F ∧ f.indices 17=F+2*(2*n+1) ∧
      g.degree<((2*n+1:ℕ):WithBot ℕ) ∧ (∀ i<2*n+1,readComplex f.memory F i=g.coeff i) ∧
      (∀ x : ℕ,x<F ∨ F+2*(2*n+1) ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,34600 ≤ i → f.indices i=s.indices i) ∧ (∀ i : ℕ,1 ≤ i → f.registers i=s.registers i) := by
  let u1:=kernelJump layout s
  have he1 : execute (paddedKernel layout) 1 s=some u1 := kernelReturn_execute layout s hf
  obtain ⟨he2,hs2⟩:=prepare_execute layout u1 rfl
  let u2:=run prepareAssignments u1
  have he3 : execute (paddedKernel layout) 2 u2=some (countReady layout u2) :=
    choose_execute layout u2 hs2 (by simp [u2,run,prepareAssignments,applyAssignment,destination,value,u1,kernelJump])
  let u3:=countReady layout u2
  obtain ⟨hTarget,hOld,hSource,hOut,hP,hSource0,hOut0,hZero⟩:=prepare_fields n K gs F u1
    (by simp [u1,kernelJump]) (by simpa [u1,kernelJump] using hn)
    (by simpa [u1,kernelJump] using hK) (by simpa [u1,kernelJump] using hGS)
    (by simpa [u1,kernelJump] using hF)
  have hm3 : u3.memory=s.memory := by simp [u3,countReady,u2,run_memory,u1,kernelJump]
  have hr3 : u3.registers=s.registers := by simp [u3,countReady,u2,run_reals,u1,kernelJump]
  have hP3 : u3.indices 0=2*n+1 := by simpa [u3,countReady] using hP
  have hM3 : u3.indices 1=min K (2*n+1) := by
    change min ((run prepareAssignments u1).indices 34584) ((run prepareAssignments u1).indices 34583)=_
    rw [hOld,hTarget]
  have hS3 : u3.indices 16=gs := by simpa [u3,countReady] using hSource0
  have hF3 : u3.indices 17=F := by simpa [u3,countReady] using hOut0
  have hTarget3 : u3.indices 34583=2*n+1 := by simpa [u3,countReady] using hTarget
  have hOut3 : u3.indices 34586=F := by simpa [u3,countReady] using hOut
  have hZero3 : u3.indices 34580=0 := by simpa [u3,countReady] using hZero
  obtain ⟨tc,w,heC,hsC,hpcC,hCopy,htC⟩:=NLAPolynomialPadCopy.padCopyProgram_in_caller
    (beforePadding layout) (finishBlock layout) (paddingStop layout)
    (2*n+1) (min K (2*n+1)) gs F g (min_le_right _ _)
    (Or.inr (Or.inr (by have h:=min_le_left K (2*n+1);omega)))
    u3 (by simp [u3,countReady,beforePadding_length]) hP3 hM3 hS3 hF3
    (by intro i hi;rw [hm3];exact hWords i (lt_of_lt_of_le hi (min_le_left _ _)))
  rw [←as_padding_embed] at heC hsC
  obtain ⟨heF,hhF⟩:=finish_execute layout w hsC
  let f:=finishState layout w
  have hTargetW : w.indices 34583=2*n+1 := (hCopy.indices _ (by decide)).trans hTarget3
  have hOutW : w.indices 34586=F := (hCopy.indices _ (by decide)).trans hOut3
  have hZeroW : w.indices 34580=0 := (hCopy.indices _ (by decide)).trans hZero3
  obtain ⟨h0,h16,h17⟩:=finish_fields layout (2*n+1) F w hTargetW hOutW hZeroW
  have hmF : f.memory=w.memory := finish_memory layout w
  have hrF : f.registers=w.registers := finish_registers layout w
  refine ⟨1+9+2+tc+5,f,?_,hhF,finish_pc layout w,by omega,h0,h16,h17,?_,?_,?_,?_,?_⟩
  · rw [execute_add,execute_add,execute_add,execute_add,he1,Option.bind_some,he2,Option.bind_some,he3,Option.bind_some,heC,Option.bind_some];exact heF
  · exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast (show g.natDegree<2*n+1 by omega))
  · intro i hi
    rw [hmF]
    simpa only [NLADiscriminantPadAlgebra.truncate_prefix_eq_self K n hKpos g hDegree hSharp] using hCopy.coefficients i hi
  · intro x hx;exact (congrFun hmF x).trans ((hCopy.memory x hx).trans (congrFun hm3 x))
  · intro i hi
    rw [finish_high layout w i hi,hCopy.indices i (by omega)]
    change (Function.update u2.indices 1 (min (u2.indices 34584) (u2.indices 34583))) i=s.indices i
    rw [Function.update_of_ne (by omega : i≠1),prepare_high u1 i hi]
    simp [u1,kernelJump,Function.update_of_ne (by omega : i≠34580)]
  · intro i hi;exact (congrFun hrF i).trans ((hCopy.registers i hi).trans (congrFun hr3 i))

end NLADiscriminantPadSuffix
