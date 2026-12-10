module


public import SpectralRegularisation.Implementation.RootAssemblyGridFoundWork
public import SpectralRegularisation.Implementation.RootAssemblyGridStartsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridSelect
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootAssemblyGridScan
open scoped BigOperators

def gridProgram : Program :=
  sequenceProgram (sequenceProgram (sequenceProgram rowStart (selectProgram false)) columnStart) (selectProgram true)

/-- The input has an array of five contiguous real words per rectangle.
Index register 11 holds the number of rectangles, 16 their base address and
17 the integer half-width. Output real registers 8 and 13 are the chosen
integer coordinates. The scan does not write memory. -/
theorem grid_run (s : MachineState) (x y R : ℕ→ℝ)
    (table : Records s.memory (s.indices 16) (s.indices 11) x y R)
    (pos : ∀ i : Fin (s.indices 11),1≤R i)
    (budget : (∑ i : Fin (s.indices 11),25*(R i)^2)<(2*(s.indices 17:ℝ)+1)^2) :
    ∃ t f,execute gridProgram t {s with pc:=0}=some f ∧ Halted gridProgram f ∧
      t≤2*((2*s.indices 17+1)*(19*s.indices 11+12))+20 ∧
      f.memory=s.memory ∧ (∀ j,22≤j → f.indices j=s.indices j ∧ f.registers j=s.registers j) ∧
      ∃ a∈side (s.indices 17),∃ b∈side (s.indices 17),f.registers 8=(a:ℝ) ∧
        f.registers 13=(b:ℝ) ∧ ∀ i : Fin (s.indices 11),R i<max (|(a:ℝ)-x i|) (|(b:ℝ)-y i|) := by
  obtain ⟨p,ep,hp,p1,p0,pw,pi,p8,p12,p14,pr,pm⟩:=row_start s
  obtain ⟨u,h,eh,hh,tu,hu⟩:=select_run false p p14 p1 p0
  have pn:=pi 11 (by decide) (by decide) (by decide)
  have pb:=pi 16 (by decide) (by decide) (by decide)
  have pq:=pi 17 (by decide) (by decide) (by decide)
  obtain ⟨a,ha,va,ga⟩:=row_found x y R hu pw (by simpa only [pm,pb,pn] using table)
    p8 p12 (by rw [pn];exact pos) (by rw [pn];exact budget)
  rw [pn] at ga
  have e1:=execute_sequence rowStart (selectProgram false) {s with pc:=0} p h 9 u ep hp eh
  have h1:=halted_sequence rowStart (selectProgram false) h hh
  obtain ⟨v,ev,hv,v0,vi,v8,v9,v12,v14,vr,vm⟩:=column_start h
  have e2:=execute_sequence (sequenceProgram rowStart (selectProgram false)) columnStart {s with pc:=0} _ v (9+1+u) 6 e1 h1 ev
  have h2:=halted_sequence (sequenceProgram rowStart (selectProgram false)) columnStart v hv
  have hi (j : ℕ) (a : j≠10) (b : j≠15) (c : j≠20) :=hu.indices j a b c
  have hr14:=hu.reals 14 (by decide) (by decide) (by decide)
  have yn: v.indices 11=s.indices 11 := (vi 11 (by decide)).trans ((hi 11 (by decide) (by decide) (by decide)).trans pn)
  have yb: v.indices 16=s.indices 16 := (vi 16 (by decide)).trans ((hi 16 (by decide) (by decide) (by decide)).trans pb)
  have yq: h.indices 17=s.indices 17 := (hi 17 (by decide) (by decide) (by decide)).trans pq
  have yw: v.indices 21=2*s.indices 17+1 := (vi 21 (by decide)).trans ((hi 21 (by decide) (by decide) (by decide)).trans pw)
  have yo: v.indices 14=1 := (vi 14 (by decide)).trans ((hi 14 (by decide) (by decide) (by decide)).trans p1)
  have ym: v.memory=s.memory:=vm.trans (hu.mem.trans pm)
  obtain ⟨w,f,ef,hf,tw,hfoc⟩:=select_run true v (v14.trans (hr14.trans p14)) yo v0
  have e3:=execute_sequence (sequenceProgram (sequenceProgram rowStart (selectProgram false)) columnStart)
    (selectProgram true) {s with pc:=0} _ f (9+1+u+1+6) w e2 h2 ef
  obtain ⟨b,hb,vb,good⟩:=column_found x y R a hfoc yw (by simpa only [ym,yb,yn] using table)
    (v8.trans va) (by simpa only [yq] using v9) v12 (by rw [yn];exact pos) (by rw [yn];exact ga)
  rw [yn] at good
  rw [pw,pn] at tu
  rw [yw,yn] at tw
  refine ⟨_,_,e3,halted_sequence _ _ _ hf,by omega,hfoc.mem.trans ym,?_,a,ha,b,hb,?_,vb,good⟩
  · intro j hj
    have j8 : j≠candidate false := by change j≠8;omega
    have j9 : j≠candidate true := by change j≠9;omega
    exact ⟨(hfoc.indices j (by omega) (by omega) (by omega)).trans ((vi j (by omega)).trans
      ((hi j (by omega) (by omega) (by omega)).trans (pi j (by omega) (by omega) (by omega)))),
      (hfoc.reals j (by omega) (by omega) j9).trans ((vr j hj).trans ((hu.reals j (by omega) (by omega) j8).trans (pr j hj)))⟩
  · exact (hfoc.reals 8 (by decide) (by decide) (by decide)).trans (v8.trans va)

end NLARootAssemblyGridSelect
end
