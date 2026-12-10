module

public import SpectralRegularisation.Implementation.QuotientProductWrapperPreparedWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductWrapperPositive
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAQuotientProductWrapperProgram NLAQuotientProductWrapperCalls
open NLAQuotientProductWrapperCached NLAQuotientProductWrapperGeometry
open NLAQuotientProductWrapperEffects NLAQuotientProductWrapperKernels
open NLAQuotientProductWrapperPrepared

structure Result (P out : ℕ) (p q : Polynomial ℂ) (initial final : MachineState) : Prop where
 metadata : final.indices 0=2*P ∧ final.indices 15=out ∧
  final.indices 16=workspaceEnd P out ∧ final.indices 17=workspaceEnd P out ∧
  final.indices 18=workspaceEnd P out
 values : ∀i,i<2*P → readComplex final.memory out i=(p*q).coeff i
 effect : Effect P out initial final

theorem positive_execution (P a b out : ℕ) (p q : Polynomial ℂ) (s : MachineState)
    (hpos : 0<P) (hp : p.degree<(P:WithBot ℕ)) (hq : q.degree<(P:WithBot ℕ))
    (hA : Separated P a out) (hB : Separated P b out)
    (hpc : s.pc=0) (hP : s.indices 0=P) (ha : s.indices 15=a)
    (hb : s.indices 16=b) (ho : s.indices 17=out)
    (hwA : ∀i,i<P → readComplex s.memory a i=p.coeff i)
    (hwB : ∀i,i<P → readComplex s.memory b i=q.coeff i) :
    ∃ticks f,execute wrapperProgram ticks s=some f ∧ f.pc=address 13 ∧
      Result P out p q s f ∧
      ticks ≤ (6*NLAQuotientProductDFSClock.localConstant+32)*
        NLAFixedArityToom.paddedCount 2 P*(Nat.clog 2 P+1)^3+
        3*Nat.clog 2 P+38*NLAFixedArityToom.paddedCount 2 P+22*P+124 := by
 let h:=Nat.clog 2 P
 let N:=NLAFixedArityToom.paddedCount 2 P
 let arena:=out+4*P+4*N
 have hN : N=2^h := rfl
 obtain ⟨t0,u,he0,hpc0,hu,hPN,hupper,hclock0⟩:=
  prepared_inputs P a b out p q s hpos hp hq hA hB hpc hP ha hb ho hwA hwB
 let v:=prepared 8 9 dfsAssignments u
 have he1:=setup_execution 8 9 dfsAssignments (by decide) rfl u hpc0
 have hcv:=cached_prepared P a b out h N 8 9 dfsAssignments (Or.inr (Or.inl rfl)) u hu.cached
 have hready:=dfs_ready P a b out h N {u with pc:=0}
  (cached_pc P a b out h N 0 u hu.cached)
 obtain ⟨t2,w,he2,hpc2,hr,hclock2⟩:=
  dfs_call h arena (out+4*P) (out+4*P+2*N) v rfl
   hready.1 hready.2.1 hready.2.2.1 hready.2.2.2
   (by rw [←hN];dsimp only [arena];omega)
   (by rw [←hN];dsimp only [arena];omega)
 have hcw:=cached_transfer P a b out h N v w hcv (by
  intro i hi
  exact hr.indexFrame i (by omega))
 have hleft : NLAQuotientFFTCoefficientCodec.prefixPolynomial N
     (readComplex v.memory (out+4*P))=p :=
  prefix_recover N P (out+4*P) p v.memory hPN hp (by
   intro i hi
   rw [prepared_memory]
   exact hu.leftWords i hi)
 have hright : NLAQuotientFFTCoefficientCodec.prefixPolynomial N
     (readComplex v.memory (out+4*P+2*N))=q :=
  prefix_recover N P (out+4*P+2*N) q v.memory hPN hq (by
   intro i hi
   rw [prepared_memory]
   exact hu.rightWords i hi)
 have hproduct : NLAQuotientProductDFSData.nodeProduct h (out+4*P)
     (out+4*P+2*N) v.memory=p*q := by
  unfold NLAQuotientProductDFSData.nodeProduct NLAQuotientProductBaseData.inputProduct
  rw [←hN,hleft,hright]
 let x:=prepared 10 11 copyAssignments w
 have he3:=setup_execution 10 11 copyAssignments (by decide) rfl w hpc2
 have hcx:=cached_prepared P a b out h N 10 11 copyAssignments (Or.inr (Or.inr rfl)) w hcw
 have hcopy:=copy_ready P a b out h N {w with pc:=0}
  (cached_pc P a b out h N 0 w hcw)
 obtain ⟨t4,y,he4,hpc4,hvalues,hm4,hi4,hre4,hclock4⟩:=
  copy_call (2*P) arena out x rfl hcopy.1 hcopy.2.1 hcopy.2.2.1 hcopy.2.2.2
   (Or.inr (output_copy_separate P N out))
 have hcy:=cached_transfer P a b out h N x y hcx (by
  intro i hi
  exact hi4 i (by omega))
 let f:=prepared 12 13 returnAssignments y
 have he5:=setup_execution 12 13 returnAssignments (by decide) rfl y hpc4
 have hreturn:=return_ready P a b out {y with pc:=0} (core_pc P a b out 0 y hcy.toCore)
 have hef : Effect P out s f :=
  effect_trans P out s y f
   (effect_trans P out s x y
    (effect_trans P out s w x
     (effect_trans P out s v w
      (effect_trans P out s u v hu.effect
       (prepared_effect P out 8 9 dfsAssignments (by simp [dfsAssignments,destination]) u))
      (dfs_effect P N h arena (out+4*P) (out+4*P+2*N) out v w hN rfl hupper hr))
     (prepared_effect P out 10 11 copyAssignments (by simp [copyAssignments,destination]) w))
    (copy_effect P out x y hm4 hi4 hre4))
   (prepared_effect P out 12 13 returnAssignments (by simp [returnAssignments,destination]) y)
 change execute wrapperProgram 5 u=some v at he1
 change execute wrapperProgram 5 w=some x at he3
 change execute wrapperProgram 9 y=some f at he5
 refine ⟨t0+(5+(t2+(5+(t4+9)))),f,?_,rfl,?_,?_⟩
 · rw [execute_add,he0,Option.bind_some,execute_add,he1,Option.bind_some,
    execute_add,he2,Option.bind_some,execute_add,he3,Option.bind_some,
    execute_add,he4,Option.bind_some,he5]
 · refine ⟨hreturn,?_,hef⟩
   intro i hi
   rw [prepared_memory]
   rw [hvalues i hi,prepared_memory]
   have hh:=hr.values i (by rw [←hN];omega)
   rw [hproduct] at hh
   exact hh
 · rw [←hN] at hclock2
   change t0 ≤ 3*h+38*N+93 at hclock0
   change t0+(5+(t2+(5+(t4+9)))) ≤ (6*NLAQuotientProductDFSClock.localConstant+32)*N*(h+1)^3+3*h+38*N+22*P+124
   omega

end NLAQuotientProductWrapperPositive
