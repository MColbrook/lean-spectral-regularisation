module

/- Separately versioned count-slot normalization. Reuses ROOT SmallAnnulusRootWork
static control, proof architecture and mathematical contracts with attribution.
Only the imported triage kernel is replaced by its proved tail-normalized version;
all original ROOT source files stay byte-identical. No duplicate old math credit. -/
public import SpectralRegularisation.Implementation.SmallAnnulusCountNormalizedOffsetQueryWork

@[expose] public section

/-! Complete ordinary-input bounded-degree three-query execution. The mean,
both offsets, target counts, endpoint arrays and all branches are computed.
No root ordering, centre, shell or successful execution is an input. Every
counted-circle result now uses physical slot1, derived by the normalized triage
traces. Factor recovery remains separate. -/
noncomputable section
set_option autoImplicit false
namespace NLASmallAnnulusCountNormalizedRoot
open Polynomial DeterministicSpectralRegularisation NLASmallAnnulusCountNormalizedProgram
  NLASmallAnnulusCountNormalizedQueryCall NLASmallAnnulusCountNormalizedOffsetQuery NLASmallAnnulusShell
  NLARootShellMass NLAAnnulusCountNormalizedOutcome NLARootRadiusEndpoints

def clock (radix m B : ℕ) : ℕ:=3*queryClock radix m B+30

theorem successful_flags {radix m B source arena : ℕ} {p : ℂ[X]}
    {roots : Fin m → ℂ} {centre : ℂ} {initial final : MachineState}
    (h : QueryFacts radix m B source arena p roots centre initial final)
    (hPositive : 0<final.indices 3) : final.indices 3=1 ∨ final.indices 3=2 := by
  rcases h.geometric with hs|hc|hk
  · omega
  · obtain ⟨k,_,_,hFlag,_⟩:=hc
    exact Or.inl hFlag
  · obtain ⟨k,_,_,hFlag,_⟩:=hk
    exact Or.inr hFlag

theorem smallProgram_correct (radix m B source arena : ℕ) (hRadix : 2 ≤ radix)
    (hm : 2 ≤ m) (hSmall : m ≤ 200) (p : ℂ[X]) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=0) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hWords : ∀ i < m+1, NLAPolynomialDegree.readComplex initial.memory source i=p.coeff i) :
    ∃ roots : Fin m → ℂ, ∃ centre : ℂ, ∃ ticks final,
      execute (smallProgram radix) ticks initial=some final ∧ Halted (smallProgram radix) final ∧
      final.pc=address radix 5 ∧ ticks ≤ clock radix m B ∧ ‖centre‖ ≤ 9 ∧
      QueryFacts radix m B source arena p roots centre initial final ∧
      (final.indices 3=1 ∨ final.indices 3=2) := by
  have hp0 : initial.pc=address radix 0:=by simpa only [address,List.take_zero,List.sum_nil] using hpc
  obtain ⟨a,t0,s0,he0,ht0,hf0,hpFirst,hn0⟩:=
    mean_query_call radix m B source arena hRadix hm hSmall p hMonic hDegree hDisk hSeparate
      initial hp0 hM hSource hArena hB hWords
  by_cases hNonzero0 : s0.indices 3≠0
  · have hPos0 : 0<s0.indices 3:=Nat.pos_of_ne_zero hNonzero0
    have hpEnd : s0.pc=address radix 5:=
      hpFirst.trans (by simp [nextAddress,hf0.cache.zero,hPos0])
    exact ⟨a,rootMean a,t0,s0,he0,program_halted radix s0 hpEnd,hpEnd,
      by dsimp [clock];omega,hn0.trans (by norm_num),hf0,successful_flags hf0 hPos0⟩
  · have hThin0 : s0.indices 3=0:=by omega
    have hp1 : s0.pc=address radix 1:=
      hpFirst.trans (by simp [nextAddress,hf0.cache.zero,hThin0])
    obtain ⟨b,t1,s1,he1,ht1,hf1,hpSecond,hn1,hSaved,hRadius⟩:=
      real_query_step radix m B source arena hRadix hm hSmall p hMonic hDegree hDisk hSeparate
        a initial s0 hf0 hThin0 hp1
    have he01 : execute (smallProgram radix) (t0+t1) initial=some s1 := by
      rw [execute_add,he0,Option.bind_some]
      exact he1
    by_cases hNonzero1 : s1.indices 3≠0
    · have hPos1 : 0<s1.indices 3:=Nat.pos_of_ne_zero hNonzero1
      have hpEnd : s1.pc=address radix 5:=
        hpSecond.trans (by simp [nextAddress,hf1.cache.zero,hPos1])
      exact ⟨b,rootMean a+((2*s0.registers 1:ℝ):ℂ),t0+t1,s1,
        he01,program_halted radix s1 hpEnd,hpEnd,by dsimp [clock];omega,
        hn1,hf1,successful_flags hf1 hPos1⟩
    · have hThin1 : s1.indices 3=0:=by omega
      have hp3 : s1.pc=address radix 3:=
        hpSecond.trans (by simp [nextAddress,hf1.cache.zero,hThin1])
      have hn2 := (offset_centres_norm_le_nine hm a hf0.unit _ s0 hf0.old_geometric hThin0).2
      obtain ⟨c,t2,s2,he2,ht2,hf2,hpEnd⟩:=
        imaginary_query_step radix m B source arena hRadix hm hSmall p hMonic hDegree hDisk hSeparate
          b (rootMean a+((2*s0.registers 1:ℝ):ℂ)) (rootMean a) (s0.registers 1)
          initial s1 hf1 hp3 hSaved hRadius hn2
      have he012 : execute (smallProgram radix) (t0+t1+t2) initial=some s2 := by
        rw [execute_add,he01,Option.bind_some]
        exact he2
      have hNonzero2 : s2.indices 3≠0 := by
        intro hThin2
        exact three_thin_queries_impossible hm p a b c hf0.factor hf1.factor hf2.factor
          (max (1+‖rootMean a‖) (4*threshold B))
          (max (1+‖rootMean a+((2*s0.registers 1:ℝ):ℂ)‖) (4*threshold B))
          (max (1+‖rootMean a+Complex.I*((2*s0.registers 1:ℝ):ℂ)‖) (4*threshold B))
          s0 s1 s2 hf0.old_geometric hf1.old_geometric hf2.old_geometric hThin0 hThin1 hThin2
      exact ⟨c,rootMean a+Complex.I*((2*s0.registers 1:ℝ):ℂ),t0+t1+t2,s2,
        he012,program_halted radix s2 hpEnd,hpEnd,by dsimp [clock];omega,
        hn2,hf2,successful_flags hf2 (Nat.pos_of_ne_zero hNonzero2)⟩

end NLASmallAnnulusCountNormalizedRoot
end
