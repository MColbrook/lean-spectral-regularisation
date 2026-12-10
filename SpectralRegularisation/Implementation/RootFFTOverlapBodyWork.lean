module

public import SpectralRegularisation.Implementation.RootFFTOverlapDataWork
public import SpectralRegularisation.Implementation.RootFFTOverlapGeometryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootFFTOverlapDecoder
open DeterministicSpectralRegularisation NLAToomWeightedAccumulate

structure BodyOutput (L b source output q : ℕ) (s f : MachineState) : Prop where
  cache : Cache L b source output (q+1) f
  values : ∀i,i < 2*b → complexWord f.memory (output+q*(2*b)) i=
    complexWord s.memory (output+q*(2*b)) i+
      (L:ℂ)⁻¹*complexWord s.memory (source+reverseIndex L q*(4*b)) i
  memoryFrame : ∀x,x < output+q*(2*b) ∨ output+q*(2*b)+4*b ≤ x →
    f.memory x=s.memory x
  indexFrame : ∀i,65100 ≤ i → f.indices i=s.indices i
  realFrame : ∀r,10 ≤ r → f.registers r=s.registers r

theorem body_execute (L b source output q : ℕ) (s : MachineState)
    (hp : s.pc=0) (hc : Cache L b source output q s) (hq : q < L-1) :
    ∃ticks,∃f,execute loopProgram ticks s=some f ∧
      ticks ≤ 44*b+15 ∧ BodyOutput L b source output q s f ∧ f.pc=0 := by
  have ha : s.indices 65010 < s.indices 65011 := by rw [hc.counter,hc.limitWord]; exact hq
  have hepre:=prefix_execute s hp ha
  obtain ⟨hpc,hcount,hsource,houtput,hscalar⟩:=prepared_values hc
  have hsep:=block_separation L b source output q hc.inputs.positive hq hc.inputs.separation
  obtain ⟨t,u,he,hstop,hpcu,hw,hm,hn,hi,hr,ht⟩:=
    accumulateProgram_in_caller loopBefore [.halt] (.indexAdd 65010 65010 65012 0)
      (2*b) (source+reverseIndex L q*(4*b)) (output+q*(2*b))
      (L:ℂ)⁻¹ (prepared s) (by simpa [loopBefore_length] using hpc)
      hcount hsource houtput hscalar hsep
  change execute loopProgram t (prepared s)=some u at he
  change loopProgram[u.pc]?=some (.indexAdd 65010 65010 65012 0) at hstop
  have hu:=cache_of_large_frames (prepared_cache hc) hi hr
  refine ⟨(if s.indices 65010 < s.indices 65012 then 9 else 8)+t+1,
    incremented u,?_,?_,?_,rfl⟩
  · rw [show (if s.indices 65010 < s.indices 65012 then 9 else 8)+t+1=
        (if s.indices 65010 < s.indices 65012 then 9 else 8)+(t+1) by omega,
      execute_add,hepre,Option.bind_some,execute_add,he,Option.bind_some]
    exact loop_stop_execute u hstop
  · have hpre : (if s.indices 65010 < s.indices 65012 then 9 else 8) ≤ 9 := by
      split <;> decide
    omega
  · constructor
    · exact incremented_cache hu
    · intro i hI
      simpa only [incremented_memory,prepared_memory] using hw i hI
    · intro x hx
      have hx' : x < output+q*(2*b) ∨ output+q*(2*b)+2*(2*b) ≤ x := by omega
      exact (hm x hx').trans (congrFun (prepared_memory s) x)
    · intro i hI
      exact (incremented_high u i hI).trans ((hi i (by omega)).trans (prepared_high s i hI))
    · intro r hR
      exact (hr r (by omega)).trans (congrFun (prepared_registers s) r)

end NLARootFFTOverlapDecoder
end
