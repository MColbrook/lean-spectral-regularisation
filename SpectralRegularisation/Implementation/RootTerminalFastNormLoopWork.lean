module

public import SpectralRegularisation.Implementation.RootTerminalFastNormStepsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalFastNorm
open DeterministicSpectralRegularisation
open NLAIndividualReferenceSelectorPowerMath

theorem factor_next (j : ℕ) : factor (j+1)=(factor j)^2 := by
  simp [factor,Nat.pow_succ,pow_mul]

theorem factor_mono (j : ℕ) : factor j≤factor (j+1) := by
  unfold factor
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

theorem join_steps {c : Program} {s u v : MachineState} {a b : ℕ}
    (first : execute c a s=some u) (second : execute c b u=some v) :
    execute c (a+b) s=some v := by rw [execute_add,first];exact second

theorem inner_upto (s : MachineState) (pc : s.pc=10) (start : s.registers 3=2)
    (pos : 0<s.registers 1) (j : ℕ) (chosen : (s.registers 1*factor j)^2≤s.registers 2) :
    ∃ f, execute searchProgram (5*j) s=some f ∧ f.pc=10 ∧ f.registers 3=factor j ∧
      f.registers 1=s.registers 1 ∧ SearchFrame s f := by
  induction j with
  | zero => exact ⟨s,rfl,pc,by simpa [factor] using start,rfl,SearchFrame.refl s⟩
  | succ j ih =>
    have bound : (s.registers 1*factor j)^2≤s.registers 2 := by
      exact (pow_le_pow_left₀ (mul_nonneg pos.le (factor_pos _).le)
        (mul_le_mul_of_nonneg_left (factor_mono j) pos.le) 2).trans chosen
    obtain ⟨u,run,up,uq,ud,frame⟩:=ih bound
    have au := frame.same_real 2 (by decide) (by decide) (by decide) (by decide)
    obtain ⟨v,next,vp,vq,vd,frame'⟩:=inner_double u up (by simpa [ud,uq,au,←factor_next] using chosen)
    exact ⟨v,by simpa [Nat.mul_succ] using join_steps run next,vp,
      by rw [vq,uq,←factor_next],vd.trans ud,frame.trans frame'⟩

theorem search_outer (k : ℕ) (s : MachineState) (pc : s.pc=6) (two : s.registers 7=2)
    (pos : 0<s.registers 1) (low : (s.registers 1)^2≤s.registers 2)
    (bound : s.registers 2<(s.registers 1)^2*powerValue k) :
    ∃ t f, execute searchProgram t s=some f ∧ f.pc=16 ∧ t≤6*(k+1)^2+3 ∧
      0<f.registers 1 ∧ (f.registers 1)^2≤s.registers 2 ∧
      s.registers 2<4*(f.registers 1)^2 ∧ SearchFrame s f := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    by_cases hit : 4*(s.registers 1)^2≤s.registers 2
    · obtain ⟨j,jk,lo,hi⟩:=exponent_slot _ _ _ hit bound
      obtain ⟨u,enter,up,uq,ud,frameU⟩:=outer_enter s pc two hit
      have ua:=frameU.same_real 2 (by decide) (by decide) (by decide) (by decide)
      have uj : (u.registers 1*factor j)^2≤u.registers 2 := by
        simpa [mul_pow,factor_square,ua,ud] using lo
      obtain ⟨v,inner,vp,vq,vd,frameV⟩:=inner_upto u up uq (ud ▸ pos) j uj
      have frameSV:=frameU.trans frameV
      have va:=frameSV.same_real 2 (by decide) (by decide) (by decide) (by decide)
      have vstop : v.registers 2<(v.registers 1*(v.registers 3)^2)^2 := by
        rw [va,vd,ud,vq,←factor_next,mul_pow,factor_square]
        exact hi
      obtain ⟨z,commit,zp,zd,frameZ⟩:=inner_commit v vp vstop
      have frameSZ:=frameSV.trans frameZ
      have za:=frameSZ.same_real 2 (by decide) (by decide) (by decide) (by decide)
      have ztwo:=(frameSZ.same_real 7 (by decide) (by decide) (by decide) (by decide)).trans two
      have zscale : z.registers 1=s.registers 1*factor j := by rw [zd,vd,ud,vq]
      have zl : (z.registers 1)^2≤z.registers 2 := by simpa [zscale,mul_pow,factor_square,za] using lo
      have zh : z.registers 2<(z.registers 1)^2*powerValue j := by
        rw [za,zscale,mul_pow,factor_square,mul_assoc,←sq, powerValue_square]
        exact hi
      obtain ⟨t,f,rest,fp,ft,fd,fl,fu,frameF⟩:=ih j jk z zp ztwo (zscale ▸ mul_pos pos (factor_pos j)) zl zh
      refine ⟨4+5*j+5+t,f,join_steps (join_steps (join_steps enter inner) commit) rest,fp,?_,fd,fl.trans_eq za,za ▸ fu,frameSZ.trans frameF⟩
      have grow : (j+2)^2≤(k+1)^2 := Nat.pow_le_pow_left (by omega) _
      nlinarith only [grow,ft]
    · obtain ⟨f,run,fp,fd,frame⟩:=outer_leave s pc two (lt_of_not_ge hit)
      exact ⟨3,f,run,fp,by omega,fd ▸ pos,fd ▸ low,fd ▸ lt_of_not_ge hit,frame⟩

#print axioms search_outer
end NLARootTerminalFastNorm
end
