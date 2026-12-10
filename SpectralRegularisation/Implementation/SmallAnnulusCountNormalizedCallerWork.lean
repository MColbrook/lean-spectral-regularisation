module

/- Separately versioned count-slot normalization. Reuses ROOT SmallAnnulusCallerWork
static control, proof architecture and mathematical contracts with attribution.
Only the imported triage kernel is replaced by its proved tail-normalized version;
all original ROOT source files stay byte-identical. No duplicate old math credit. -/
public import SpectralRegularisation.Implementation.SmallAnnulusCountNormalizedRootWork

@[expose] public section

/-! The whole bounded-degree search in an arbitrary caller. The fetched
continuation is not executed. Every factorization, physical endpoint/cache,
successful circle/cluster alternative and frame refers to the ordinary
original polynomial input; no intermediate centre or successful trace is
assumed. The circle count is always the physical index slot1 in the strong outcome. -/
noncomputable section
set_option autoImplicit false
namespace NLASmallAnnulusCountNormalizedCaller
open Polynomial DeterministicSpectralRegularisation NLASmallAnnulusCountNormalizedProgram
  NLASmallAnnulusCountNormalizedQueryCall NLASmallAnnulusCountNormalizedRoot NLAAnnulusCountNormalizedOutcome
  NLARootRadiusEndpoints

theorem facts_relocate_final {radix m B source arena : ℕ} {p : ℂ[X]}
    {roots : Fin m → ℂ} {centre : ℂ} {initial final : MachineState}
    (offset : ℕ) (h : QueryFacts radix m B source arena p roots centre initial final) :
    QueryFacts radix m B source arena p roots centre initial (relocateState offset final) := by
  refine ⟨h.factor,h.order,h.unit,h.left,h.right,
    NLAAnnulusQuerySetup.Cache.transfer _ _ _ _ _ _ h.cache (fun _ _ => rfl),
    h.centre,h.endpoints,h.lower_monotone,h.upper_monotone,h.words,
    h.memory_frame,h.index_frame,h.real_frame,?_⟩
  change GeometricOutcome m B 1 (m-1) (fun i => ‖roots i-centre‖)
    (max (1+‖centre‖) (4*threshold B)) final
  exact h.geometric

theorem smallProgram_in_caller (radix m B source arena : ℕ) (hRadix : 2 ≤ radix)
    (hm : 2 ≤ m) (hSmall : m ≤ 200) (p : ℂ[X]) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (before after : Program) (stop : Instruction) (initial : MachineState)
    (hpc : initial.pc=before.length) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hWords : ∀ i < m+1, NLAPolynomialDegree.readComplex initial.memory source i=p.coeff i) :
    ∃ roots : Fin m → ℂ, ∃ centre : ℂ, ∃ ticks final,
      execute (embedProgram before (smallProgram radix) after stop) ticks initial=some final ∧
      (embedProgram before (smallProgram radix) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address radix 5 ∧ ticks ≤ clock radix m B ∧ ‖centre‖ ≤ 9 ∧
      QueryFacts radix m B source arena p roots centre initial final ∧
      (final.indices 3=1 ∨ final.indices 3=2) := by
  let input : MachineState:={initial with pc:=0}
  obtain ⟨roots,centre,ticks,result,hRun,hHalt,hPc,hClock,hNorm,hFacts,hFlags⟩:=
    smallProgram_correct radix m B source arena hRadix hm hSmall p hMonic hDegree hDisk hSeparate
      input rfl hM hSource hArena hB hWords
  have hStart : relocateState before.length input=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have he:=embedProgram_execute before (smallProgram radix) after stop ticks input result hRun
  rw [hStart] at he
  have hOriginalFacts : QueryFacts radix m B source arena p roots centre initial result :=
    hFacts.prefix (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨roots,centre,ticks,relocateState before.length result,he,
    embedProgram_halt_target before (smallProgram radix) after stop result hHalt,
    congrArg (before.length+·) hPc,hClock,hNorm,facts_relocate_final before.length hOriginalFacts,hFlags⟩

end NLASmallAnnulusCountNormalizedCaller
end
