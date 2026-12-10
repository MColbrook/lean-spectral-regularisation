module

public import SpectralRegularisation.Implementation.LargeAnnulusChainCallsWork

@[expose] public section

/-! Frames for the executed finite loop. Its own remaining-count register
30030 changes; all other high index registers, including the candidate
array/frontier metadata, and all high real registers are retained. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusChainLoopFrame
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALargeAnnulusChainCalls

def Frame (radix m B source arena : ℕ) (p : ℂ[X]) (initial final : MachineState) : Prop:=
  (∀ i < m+1,readComplex final.memory source i=p.coeff i) ∧
    (∀ x,x < arena ∨ NLAReadOnlyRadiiSetup.workspaceEnd radix m B arena ≤ x →
      final.memory x=initial.memory x) ∧
    (∀ i,4805 ≤ i → i ≠ 30030 → final.indices i=initial.indices i) ∧
    (∀ i,4800 ≤ i → final.registers i=initial.registers i)

theorem frame_of_iteration {radix m B source arena : ℕ} {p : ℂ[X]}
    {initial final : MachineState}
    (h : NLALargeAnnulusIteration.Frame radix m B source arena p initial final) :
    Frame radix m B source arena p initial final :=
  ⟨h.1,h.2.1,fun i hi _=>h.2.2.1 i hi,h.2.2.2⟩

theorem frame_refl (radix m B source arena : ℕ) (p : ℂ[X]) (s : MachineState)
    (hWords : ∀ i<m+1,readComplex s.memory source i=p.coeff i) :
    Frame radix m B source arena p s s := by
  exact ⟨hWords,fun _ _=>rfl,fun _ _ _=>rfl,fun _ _=>rfl⟩

theorem frame_trans {radix m B source arena : ℕ} {p : ℂ[X]}
    {initial middle final : MachineState}
    (hFirst : Frame radix m B source arena p initial middle)
    (hSecond : Frame radix m B source arena p middle final) :
    Frame radix m B source arena p initial final := by
  exact ⟨hSecond.1,fun x hx=>(hSecond.2.1 x hx).trans (hFirst.2.1 x hx),
    fun i hi hn=>(hSecond.2.2.1 i hi hn).trans (hFirst.2.2.1 i hi hn),
    fun i hi=>(hSecond.2.2.2 i hi).trans (hFirst.2.2.2 i hi)⟩

theorem frame_after_continuation {radix m B source arena : ℕ} {p : ℂ[X]}
    {initial middle final : MachineState}
    (h : Frame radix m B source arena p initial middle)
    (hMem : final.memory=middle.memory)
    (hReal : ∀ i,i≠0 → i≠1 → final.registers i=middle.registers i)
    (hIdx : ∀ i,i∉[0,15,17,197,30030] → final.indices i=middle.indices i) :
    Frame radix m B source arena p initial final := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    rw [hMem]
    exact h.1 i hi
  · intro x hx
    exact (congrFun hMem x).trans (h.2.1 x hx)
  · intro i hi hn
    have hNot : i∉[0,15,17,197,30030] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      omega
    exact (hIdx i hNot).trans (h.2.2.1 i hi hn)
  · intro i hi
    exact (hReal i (by omega) (by omega)).trans (h.2.2.2 i hi)

theorem metadata_transfer {radix m B source arena : ℕ} {p : ℂ[X]}
    {initial final : MachineState}
    (h : Frame radix m B source arena p initial final)
    (hMeta : Metadata m B source arena initial) : Metadata m B source arena final := by
  obtain ⟨hm,hs,ha,hb,hz,ho⟩:=hMeta
  exact ⟨(h.2.2.1 30000 (by omega) (by decide)).trans hm,
    (h.2.2.1 30001 (by omega) (by decide)).trans hs,
    (h.2.2.1 30002 (by omega) (by decide)).trans ha,
    (h.2.2.1 30003 (by omega) (by decide)).trans hb,
    (h.2.2.1 30024 (by omega) (by decide)).trans hz,
    (h.2.2.1 30025 (by omega) (by decide)).trans ho⟩

end NLALargeAnnulusChainLoopFrame
end
