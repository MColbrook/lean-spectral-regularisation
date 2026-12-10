module

public import SpectralRegularisation.Implementation.AnnulusCountNormalizedFromQueryWork

@[expose] public section

/-! Proof-only strengthening of the existing fixed query program. A shell
return retains the positive stored lower endpoint forced by the actual query
zero-prefix. There is no new instruction, success oracle, or runtime premise
in the later ordinary-input wrappers. -/
noncomputable section
set_option autoImplicit false
namespace NLAAnnulusCountNormalizedQueryProgress
open DeterministicSpectralRegularisation NLAAnnulusCountNormalizedProgram
  NLAAnnulusCountNormalizedControl NLAAnnulusCountNormalizedFromQuery
  NLAAnnulusCountNormalizedOutcome NLAAnnulusQueryClassification
  NLARootRadiusEndpointContract NLARootRadiusEndpoints NLAAnnulusInterval
  NLAAnnulusQueryNumerics

theorem halted_shell_count_lt (radix k g h : ℕ) (hgh : g≤h)
    (s final : MachineState) (ticks : ℕ)
    (hpc : s.pc=address radix 1) (hK : s.indices 1=k)
    (hG : s.indices 4401=g) (hH : s.indices 4402=h) (hZero : s.indices 4609=0)
    (hRun : execute (triageProgram radix) ticks s=some final)
    (hHalt : Halted (triageProgram radix) final) (hTag : final.indices 3=0) : k<g := by
  obtain ⟨ct,tag,_,hc,hCases⟩:=classify_call radix k g h hgh s hpc hK hG hH hZero
  rcases hCases with hs|hb|hl
  · exact hs.2.2
  · have hPos : 0<tag := by omega
    have hh:=program_halted radix (branchReturned radix tag s)
      (branchReturned_positive_pc radix tag s hPos)
    have heq:=(execute_halted_trace_unique (triageProgram radix) s final
      (branchReturned radix tag s) ticks ct hRun hc hHalt hh).2
    have hf:=(branchReturned_frames radix tag s).2.2.1
    rw [←heq,hTag] at hf
    omega
  · have hPos : 0<tag := by omega
    have hh:=program_halted radix (branchReturned radix tag s)
      (branchReturned_positive_pc radix tag s hPos)
    have heq:=(execute_halted_trace_unique (triageProgram radix) s final
      (branchReturned radix tag s) ticks ct hRun hc hHalt hh).2
    have hf:=(branchReturned_frames radix tag s).2.2.1
    rw [←heq,hTag] at hf
    omega

theorem triage_from_query_progress (radix m B g h left right k j : ℕ) (hm : 2 ≤ m)
    (hg : 1 ≤ g) (hgh : g ≤ h) (hhm : h < m) (hkm : k ≤ m) (hjk : j ≤ k)
    (roots : Fin m → ℂ) (c : ℂ) (hRoots : ∀ i, ‖roots i‖ ≤ 1)
    (s : MachineState) (hpc : s.pc=address radix 1) (hCount : s.indices 0=m)
    (hK : s.indices 1=k) (hG : s.indices 4401=g) (hH : s.indices 4402=h)
    (hZero : s.indices 4609=0) (hLeft : s.indices 15=left) (hRight : s.indices 16=right)
    (hSpec : ∀ i, EndpointSpec m B ‖roots i-c‖ (s.memory (left+i.val)) (s.memory (right+i.val)))
    (hMonoL : Monotone (fun i : Fin m => s.memory (left+i.val)))
    (hMonoU : Monotone (fun i : Fin m => s.memory (right+i.val)))
    (hLower : ∀ i : Fin m, i.val < k → s.memory (right+i.val) < inner m j (threshold B))
    (hUpper : ∀ i : Fin m, k ≤ i.val → outer m j (threshold B) < s.memory (left+i.val))
    (hSplit : ∀ i : Fin m, ‖roots i-c‖ < NLAAnnulusScanClient.midpoint m j (threshold B) ↔ i.val < k)
    (hZeroPrefix : ∀ cut ≤ m, (∀ i : Fin m, i.val < cut → s.memory (left+i.val)=0) → cut ≤ k)
    (hValue : s.registers 2=NLAAnnulusScanClient.midpoint m j (threshold B)) :
    ∃ ticks final, execute (triageProgram radix) ticks s=some final ∧
      Halted (triageProgram radix) final ∧ final.pc=address radix 5 ∧
      ticks ≤ 9*(h+1-g)+33 ∧ final.memory=s.memory ∧
      final.indices 15=left ∧ final.indices 16=right ∧
      (∀ i, 20 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) ∧
      GeometricOutcome m B g h (fun i => ‖roots i-c‖)
        (max (1+‖c‖) (4*threshold B)) final ∧
      (final.indices 3=0 → 0<final.memory (left+(g-1))) := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hClock,hMemory,hL,hR,hIndices,hReals,hOutcome⟩ :=
    triage_from_query radix m B g h left right k j hm hg hgh hhm hkm hjk roots c hRoots
      s hpc hCount hK hG hH hZero hLeft hRight hSpec hMonoL hMonoU hLower hUpper
      hSplit hZeroPrefix hValue
  refine ⟨ticks,final,hRun,hHalt,hPc,hClock,hMemory,hL,hR,hIndices,hReals,hOutcome,?_⟩
  intro hTag
  have hSmall:=halted_shell_count_lt radix k g h hgh s final ticks hpc hK hG hH hZero
    hRun hHalt hTag
  have hPositive:=query_count_forces_positive_start m B g k left right hg (by omega)
    hSmall (fun i=>‖roots i-c‖) s.memory hSpec hMonoL hZeroPrefix
  simpa only [hMemory] using hPositive

end NLAAnnulusCountNormalizedQueryProgress
end
