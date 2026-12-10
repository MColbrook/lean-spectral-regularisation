module


public import SpectralRegularisation.Implementation.RootAssemblyGridPairBodyWork
public import SpectralRegularisation.Implementation.RootAssemblyCountedScanWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridBuild
open DeterministicSpectralRegularisation

def pairCenter (s : MachineState) (ell k d : ℕ) :=
  (s.memory (s.indices 40+2*(k/ell)+d) -
   (s.memory (s.indices 41+2*(k%ell)+d)+s.memory (s.indices 41+2*(k%ell)+d)))/s.registers 40

def pairRadius (s : MachineState) (ell k : ℕ) := s.memory (s.indices 42+k/ell)

structure Building (s : MachineState) (ell k : ℕ) (f : MachineState) : Prop where
  ctr : f.indices 48=k
  col : f.indices 50<ell
  linear : f.indices 49*ell+f.indices 50=k
  ix : ∀ j,j<48 ∨ 73≤j → f.indices j=s.indices j
  real : ∀ j,6≤j → f.registers j=s.registers j
  fill : Filling s.memory f.memory (s.indices 43) k (fun j=>pairCenter s ell j 0)
    (fun j=>pairCenter s ell j 1) (pairRadius s ell)

def tableProgram := NLARootAssemblyCountedScan.loopCode 48 47 buildBody

theorem table_run (s : MachineState) (p ell : ℕ) (he : 0<ell)
    (nz : s.registers 40≠0) (e : s.indices 45=ell) (Nword : s.indices 47=p*ell)
    (c0 : s.indices 48=0) (i0 : s.indices 49=0) (j0 : s.indices 50=0)
    (vBefore : s.indices 40+2*p≤s.indices 43) (uBefore : s.indices 41+2*ell≤s.indices 43)
    (rBefore : s.indices 42+p≤s.indices 43) :
    ∃ t f,execute tableProgram t {s with pc:=0}=some f ∧ Halted tableProgram f ∧ t≤p*ell*48+1 ∧
      Building s ell (p*ell) f := by
  apply NLARootAssemblyCountedScan.bounded 48 47 (p*ell) 46 buildBody (Building s ell) (left:=p*ell) (i:=0)
  · intro k f pc h;exact ⟨h.ctr,h.col,h.linear,h.ix,h.real,h.fill⟩
  · intro k f h;exact ⟨h.ctr,(h.ix 47 (by decide)).trans Nword⟩
  · intro k f hk h
    have e' : f.indices 45=ell := (h.ix 45 (by decide)).trans e
    have ir : f.indices 49<p := by
      by_contra! hge
      have prod:=Nat.mul_le_mul_right ell hge
      have lin:=h.linear
      omega
    obtain ⟨di,md⟩:=coordinates h.col h.linear
    have vw (d : ℕ) (hd : d≤1) : f.memory (s.indices 40+2*f.indices 49+d)=s.memory (s.indices 40+2*f.indices 49+d) :=
      h.fill.frame _ (Or.inl (by omega))
    have uw (d : ℕ) (hd : d≤1) : f.memory (s.indices 41+2*f.indices 50+d)=s.memory (s.indices 41+2*f.indices 50+d) :=
      h.fill.frame _ (Or.inl (by have hc:=h.col;omega))
    have cr (d : ℕ) (hd : d≤1) : center f d=pairCenter s ell k d := by
      unfold center pairCenter
      rw [h.ix 40 (by decide),h.ix 41 (by decide),h.real 40 (by decide),di,md,vw d hd,uw d hd]
    have radius : rad f=pairRadius s ell k := by
      unfold rad pairRadius
      rw [h.ix 42 (by decide),di]
      exact h.fill.frame _ (Or.inl (by omega))
    have target_eq : target f=s.indices 43+5*k:=by unfold target;rw [h.ix 43 (by decide),h.ctr]
    obtain ⟨t,g,ex,hg,ct,b⟩:=build_body_run f (by rw [h.real 40 (by decide)];exact nz)
      (by rw [e'];exact h.col) (by rw [e',h.ctr];exact h.linear)
    refine ⟨t,g,ex,hg,ct,b.ctr.trans (by rw [h.ctr]),e' ▸ b.col,?_,
      fun j u=>(b.ix j u).trans (h.ix j u),fun j u=>(b.real j u).trans (h.real j u),?_⟩
    · simpa only [e',h.ctr] using b.linear
    · apply filling_succ h.fill
      · simpa only [target_eq,cr 0 (by decide),radius] using b.loX
      · simpa only [target_eq,cr 0 (by decide),radius] using b.hiX
      · simpa only [target_eq,cr 1 (by decide),radius] using b.loY
      · simpa only [target_eq,cr 1 (by decide),radius] using b.hiY
      · simpa only [target_eq,radius] using b.wt
      · simpa only [target_eq] using b.frame
  · simp
  · exact ⟨c0,j0 ▸ he,by rw [i0,j0,zero_mul,zero_add],fun _ _=>rfl,fun _ _=>rfl,filling_empty _ _ _ _ _⟩

end NLARootAssemblyGridBuild
end
