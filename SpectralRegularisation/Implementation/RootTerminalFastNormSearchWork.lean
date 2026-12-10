module

public import SpectralRegularisation.Implementation.RootTerminalFastNormEndsWork
public import SpectralRegularisation.Implementation.RootTerminalFastNormLoopWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalFastNorm
open DeterministicSpectralRegularisation
open NLAIndividualReferenceSelectorPowerMath

/-- The logarithmic depth is used only to prove termination. The program reads the
energy from real register zero and uses no array, integer register or exponent argument. -/
theorem search_correct (s : MachineState) (pc : s.pc=0) (b : ℕ)
    (pos : 0<s.registers 0) (high : s.registers 0≤(4:ℝ)^b) (low : 1≤(4:ℝ)^b*s.registers 0) :
    ∃ t f, execute searchProgram t s=some f ∧ Halted searchProgram f ∧
      t≤6*(Nat.clog 2 (b+1)+1)^2+10 ∧ 0<f.registers 1 ∧
      s.registers 0≤(f.registers 1)^2 ∧ (f.registers 1)^2≤4*s.registers 0 ∧ NormFrame s f := by
  obtain ⟨u,start,up,ud,ua,uone,utwo,frU⟩:=begin_search s pc pos
  obtain ⟨al,ah⟩:=magnitude_window pos high low
  let k:=Nat.clog 2 (b+1)
  obtain ⟨t,v,loop,vp,time,dp,dl,dh,frV⟩:=search_outer k u up utwo (by rw [ud];norm_num)
    (by simpa [ud,ua] using al) (by simpa [ud,ua,k] using ah)
  have frSV:=frU.trans frV.norm
  have vone:=(frV.same_real 6 (by decide) (by decide) (by decide) (by decide)).trans uone
  have vtwo:=(frV.same_real 7 (by decide) (by decide) (by decide) (by decide)).trans utwo
  obtain ⟨f,finish,halt,fd,frF⟩:=end_search v vp vone vtwo dp
  rw [frSV.input] at fd
  rw [ua] at dl dh
  obtain ⟨ep,el,eh⟩:=estimate_bounds pos dp dl dh
  exact ⟨5+t+2,f,join_steps (join_steps start loop) finish,halt,
    by dsimp only [k] at time; omega,fd ▸ ep,fd ▸ el,fd ▸ eh,frSV.trans frF⟩

#print axioms search_correct
end NLARootTerminalFastNorm
end
