module

public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimePipelineWork

@[expose] public section

/-! Actual first seven stages, including every cache/kernel/compiler step.
All source spans and guarded scalar divisions are derived from raw input.
There is no supplied inverse, normalization table, product or trace. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialRuntimeExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARootOldPoleInitialRuntimeProgram NLARootOldPoleInitialRuntimeCache
  NLARootOldPoleInitialRuntimePipeline

def executionSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  (sources scheme).take 7

theorem clock_bound (n coefficient s f d o u : ℕ)
    (hs : s ≤ 200*(n+1)^2) (hf : f ≤ 100*n+300) (hd : d ≤ 300*(n+1)^2)
    (ho : o ≤ (coefficient+21)*(n+1)^2) (hu : u ≤ 100*(n+1)^2) :
    s+f+d+o+u+36 ≤ (coefficient+2900)*(n+1)^2 := by
  nlinarith only [hs,hf,hd,ho,hu,Nat.zero_le n,Nat.zero_le (n*n)]

theorem execution_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (initial : MachineState) (hn : 1 ≤ initial.indices 0) (hL : 1 ≤ initial.indices 91010)
    (hd : 0 < initial.registers 90000) (hr : 0 < initial.registers 106180)
    (hX : initial.indices 91088+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hY : initial.indices 91089+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hB : initial.indices 91086+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    ∃ ticks updated saved scalar flat core direction outer,
      ChainExecution (executionSources scheme) initial ticks updated ∧
      Pipeline q R initial saved scalar flat core direction outer updated ∧
      ticks ≤ (NLARootOldPoleOuterProduct.coefficient q R+2900)*(initial.indices 0+1)^2 := by
  let saved:=run saveAssignments {initial with pc:=0}
  have hSave:=program_correct saveAssignments {initial with pc:=0} rfl
  have hSavedN:saved.indices 0=initial.indices 0:=save_frame {initial with pc:=0} 0 (by left;decide)
  have hSavedL:saved.indices 91010=initial.indices 91010:=save_frame {initial with pc:=0} 91010 (by left;decide)
  have hSavedFront:saved.indices 31=initial.indices 31:=save_frame {initial with pc:=0} 31 (by left;decide)
  obtain ⟨ts,scalar,heS,hhS,htS,hS⟩:=NLARootOldPoleInitialScalar.scalarProgram_correct
    {saved with pc:=0} rfl (by rw [hSavedN];exact hn) (by rw [hSavedL];exact hL)
    (by simpa only [saved,run_reals] using hd) (by simpa only [saved,run_reals] using hr)
  have hScalarN:scalar.indices 0=initial.indices 0:=hS.dimension.trans hSavedN
  have hScalarFront:scalar.indices 31=initial.indices 31:=
    (hS.indices 31 (by decide) (by decide) (by decide)).trans hSavedFront
  have hScalarInput:∀ i,i∈[91086,91088,91089] → scalar.indices i=initial.indices i:=by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    exact (hS.indices i (by omega) (by right;omega) (by left;omega)).trans
      (save_frame {initial with pc:=0} i (by left;omega))
  obtain ⟨tf,flat,heF,hhF,_,htF,hF⟩:=NLARootSeedFlatVectorRoot.flatVectorProgram_correct
    {scalar with pc:=0} rfl (by rw [hScalarN];exact hn)
  have hFlatN:flat.indices 0=initial.indices 0:=hF.dimension.trans hScalarN
  have hFlatFront:flat.indices 31=initial.indices 31+4*initial.indices 0:=by
    rw [hF.frontier,hF.end_pointer]
    exact congrArg₂ (fun a b=>a+4*b) hScalarFront hScalarN
  have hFlatInput:∀ i,i∈[91086,91088,91089] → flat.indices i=initial.indices i:=by
    intro i hi
    have hk:scalar.indices i=initial.indices i:=hScalarInput i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    exact (hF.high_indices i (by omega) (by left;omega) (by omega) (by omega)).trans hk
  let core:=NLARootOldPoleCoreScalar.computed {flat with pc:=0}
  have hCore:=NLARootOldPoleCoreScalar.coreProgram_correct {flat with pc:=0} rfl
  have hCoreN:core.indices 0=initial.indices 0:=
    (NLARootOldPoleCoreScalar.computed_index_frame {flat with pc:=0} 0
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hFlatN
  have hCoreFront:core.indices 31=initial.indices 31+4*initial.indices 0+2:=
    (NLARootOldPoleCoreScalar.computed_core {flat with pc:=0}).2.1.trans
      (congrArg (fun a=>a+2) hFlatFront)
  have hCoreInput:∀ i,i∈[91086,91088,91089] → core.indices i=initial.indices i:=by
    intro i hi
    have hk:flat.indices i=initial.indices i:=hFlatInput i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    exact (NLARootOldPoleCoreScalar.computed_index_frame {flat with pc:=0} i
      (by omega) (by omega) (by omega) (by omega) (by omega)).trans hk
  have hCoreQ:core.indices 91092=initial.indices 31+2*initial.indices 0:=by
    rw [NLARootOldPoleCoreScalar.computed_index_frame {flat with pc:=0} 91092
      (by decide) (by decide) (by decide) (by decide) (by decide),hF.q_pointer]
    exact congrArg₂ (fun a b=>a+2*b) hScalarFront hScalarN
  have hXCore:core.indices 91088+2*(core.indices 0*core.indices 0) ≤ core.indices 31:=by
    rw [hCoreInput 91088 (by simp),hCoreN,hCoreFront]
    omega
  have hYCore:core.indices 91089+2*(core.indices 0*core.indices 0) ≤ core.indices 31:=by
    rw [hCoreInput 91089 (by simp),hCoreN,hCoreFront]
    omega
  have hQCore:core.indices 91092+2*core.indices 0 ≤ core.indices 31:=by
    rw [hCoreQ,hCoreN,hCoreFront]
    omega
  obtain ⟨td,direction,heD,hhD,_,htD,hD⟩:=
    NLARootOldPoleDirectionProductsRoot.directionProductsProgram_correct {core with pc:=0} rfl
      (by rw [hCoreN];exact hn) hXCore hYCore hQCore
  have hDirectionN:direction.indices 0=initial.indices 0:=hD.dimension.trans hCoreN
  have hDirectionB:direction.indices 91086=initial.indices 91086:=
    (hD.high_indices 91086 (by decide) (by left;decide) (by decide) (by decide) (by decide)).trans
      (hCoreInput 91086 (by simp))
  have hDirectionFront:initial.indices 31 ≤ direction.indices 31:=by
    rw [hD.frontier,hD.end_pointer]
    change initial.indices 31 ≤ core.indices 31+2*(core.indices 0*core.indices 0)+4*core.indices 0
    rw [hCoreFront]
    omega
  have hU:direction.indices 91094+2*direction.indices 0 ≤ direction.indices 31:=by
    rw [hD.u_pointer,hD.dimension,hD.frontier,hD.end_pointer]
    dsimp only
    omega
  have hRow:direction.indices 91095+2*direction.indices 0 ≤ direction.indices 31:=by
    rw [hD.row_pointer,hD.dimension,hD.frontier,hD.end_pointer]
    dsimp only
    omega
  obtain ⟨tOuter,outer,heO,hhO,htO,hO⟩:=
    NLARootOldPoleOuterAllocated.outerProgram_correct scheme hq {direction with pc:=0} rfl hU hRow
  have hOuterN:outer.indices 0=initial.indices 0:=hO.dimension.trans hDirectionN
  have hOuterB:outer.indices 91086=initial.indices 91086:=
    (hO.indices 91086 (by decide) (by left;decide)).trans hDirectionB
  have hOuterFront:initial.indices 31 ≤ outer.indices 31:=by
    rw [hO.frontier,hO.end_pointer]
    change initial.indices 31 ≤ NLARootOldPoleOuterLayout.endPointer q R (direction.indices 0) (direction.indices 31)
    have hk:=NLARootOldPoleOuterLayout.end_covers_output q R (direction.indices 0) (direction.indices 31)
    omega
  have hBOuter:outer.indices 91086+2*(outer.indices 0*outer.indices 0) ≤ outer.indices 31:=by
    rw [hOuterB,hOuterN]
    omega
  have hPOuter:outer.indices 106200+2*(outer.indices 0*outer.indices 0) ≤ outer.indices 31:=by
    rw [hO.output_pointer,hO.dimension,hO.frontier,hO.end_pointer]
    exact NLARootOldPoleOuterLayout.end_covers_output q R (direction.indices 0) (direction.indices 31)
  obtain ⟨tu,updated,heU,hhU,htU,hUpdate⟩:=
    NLARootOldPoleUpdateExecution.updateProgram_correct {outer with pc:=0} rfl hBOuter hPOuter
  have hTrace:ChainExecution (executionSources scheme) initial
      (17+1+(ts+1+(tf+1+(12+1+(td+1+(tOuter+1+(tu+1+0))))))) updated:=by
    exact .cons _ _ initial saved updated 17 _ hSave.1 hSave.2.1
      (.cons _ _ saved scalar updated ts _ heS hhS
        (.cons _ _ scalar flat updated tf _ heF hhF
          (.cons _ _ flat core updated 12 _ hCore.1 hCore.2
            (.cons _ _ core direction updated td _ heD hhD
              (.cons _ _ direction outer updated tOuter _ heO hhO
                (.cons _ _ outer updated updated tu 0 heU hhU (.nil updated)))))))
  have hPipeline:Pipeline q R initial saved scalar flat core direction outer updated:=
    ⟨rfl,hS,hF,rfl,hD,hO,hUpdate⟩
  have hClock:ts+tf+td+tOuter+tu+36 ≤
      (NLARootOldPoleOuterProduct.coefficient q R+2900)*(initial.indices 0+1)^2:=
    clock_bound _ _ _ _ _ _ _ (by simpa only [hSavedN] using htS)
      (by simpa only [hScalarN] using htF) (by simpa only [hCoreN] using htD)
      (by simpa only [hDirectionN] using htO) (by simpa only [hOuterN] using htU)
  refine ⟨ts+tf+td+tOuter+tu+36,updated,saved,scalar,flat,core,direction,outer,?_,hPipeline,hClock⟩
  convert hTrace using 1 <;> omega

end NLARootOldPoleInitialRuntimeExecution
end
