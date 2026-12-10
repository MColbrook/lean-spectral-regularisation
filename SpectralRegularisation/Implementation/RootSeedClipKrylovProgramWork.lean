module

public import SpectralRegularisation.Implementation.RootSeedKrylovMatrixWork
public import SpectralRegularisation.Implementation.RootSeedClippingMatrixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedClipKrylov
open DeterministicSpectralRegularisation NLARootSeedStages

def sources : List Program := [NLARootSeedClippingMachine.clipProgram,NLARootSeedKrylovMachine.krylovProgram]

def clipKrylovProgram : Program := stagesProgram sources

theorem matrixWords_agree (memory : ℕ → ℝ) (base n : ℕ) :
    NLARootSeedHessenbergPair.matrixWords memory base n=
      NLARootSeedKrylovWordBridge.matrixWords n base memory := by
  ext row col
  change NLAPolynomialDegree.readComplex memory base (n*row.val+col.val)=
    NLAPolynomialDegree.readComplex memory base (row.val*n+col.val)
  rw [Nat.mul_comm n row.val]

theorem layout_after_clip {s c : MachineState} (hL : NLARootSeedKrylovMachine.Layout s)
    (ho : NLARootSeedClippingMachine.Output s c) : NLARootSeedKrylovMachine.Layout c := by
  have h0:=ho.indices 0 (Or.inl (by omega))
  have h15:=ho.indices 15 (Or.inl (by omega))
  have h16:=ho.indices 16 (Or.inl (by omega))
  have h17:=ho.indices 17 (Or.inl (by omega))
  have h18:=ho.indices 18 (Or.inl (by omega))
  have h19:=ho.indices 19 (Or.inl (by omega))
  constructor
  · simpa only [h0] using hL.count
  · simpa only [h0,h15,h16] using hL.hk
  · simpa only [h0,h16,h17] using hL.kw
  · simpa only [h0,h17,h18] using hL.wx
  · simpa only [h0,h18,h19] using hL.xy

theorem krylov_correct_fixed {n : ℕ} (s : MachineState) (hn : s.indices 0=n) (hpc : s.pc=0)
    (hL : NLARootSeedKrylovMachine.Layout s) :
    ∃t f, execute NLARootSeedKrylovMachine.krylovProgram t s=some f ∧
      Halted NLARootSeedKrylovMachine.krylovProgram f ∧ t ≤ 200*(n+1)^3 ∧
      NLARootSeedKrylovMachine.Output s f ∧
      NLARootSeedKrylovWordBridge.matrixWords n (s.indices 15) f.memory=
        NLARootSeedKrylovWordBridge.matrixWords n (s.indices 15) s.memory ∧
      NLARootSeedKrylovWordBridge.matrixWords n (s.indices 16) f.memory=
        NLARootSeedKrylov.krylovMatrix (NLARootSeedKrylovWordBridge.matrixWords n (s.indices 15) s.memory) ∧
      (∀row : Fin n, NLAPolynomialDegree.readComplex f.memory (s.indices 18) row.val=
        NLARootSeedKrylov.krylovVector (NLARootSeedKrylovWordBridge.matrixWords n (s.indices 15) s.memory) n row) :=by
  subst n
  obtain ⟨t,f,he,hh,ht,ho⟩:=NLARootSeedKrylovMachine.krylovProgram_correct s hpc hL
  exact ⟨t,f,he,hh,ht,ho,ho.hmatrix,ho.basis,ho.last_vector⟩

structure Output (s f : MachineState) : Prop where
  count : f.indices 0=s.indices 0
  hbase : f.indices 15=s.indices 15
  kbase : f.indices 16=s.indices 16
  wbase : f.indices 17=s.indices 17
  xbase : f.indices 18=s.indices 18
  ybase : f.indices 19=s.indices 19
  hmatrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) f.memory=
    NLARootSeedClipping.clippedH
      (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) s.memory) (s.registers 88)
  basis : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) f.memory=
    NLARootSeedKrylov.krylovMatrix (NLARootSeedClipping.clippedH
      (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) s.memory) (s.registers 88))
  vector : ∀row : Fin (s.indices 0), NLAPolynomialDegree.readComplex f.memory (s.indices 18) row.val=
    NLARootSeedKrylov.krylovVector (NLARootSeedClipping.clippedH
      (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) s.memory) (s.registers 88)) (s.indices 0) row
  outside : ∀addr,
    (addr < s.indices 15 ∨ s.indices 15+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 16 ∨ s.indices 16+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 17 ∨ s.indices 17+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 18 ∨ s.indices 18+2*s.indices 0 ≤ addr) →
    (addr < s.indices 19 ∨ s.indices 19+2*s.indices 0 ≤ addr) → f.memory addr=s.memory addr
  indices : ∀i, 60100 ≤ i → f.indices i=s.indices i
  reals : ∀r, 10 ≤ r → f.registers r=s.registers r

theorem clipKrylov_clock_bound (N tc tk : ℕ) (hc : tc ≤ 13*N+11) (hk : tk ≤ 200*(N+1)^3) :
    tc+1+tk+1 ≤ 220*(N+1)^3 := by
  calc
    _ ≤ 13*N+11+1+200*(N+1)^3+1 :=by omega
    _ ≤ 220*(N+1)^3 :=by
      let T:=13*N+11+1+200*(N+1)^3+1
      calc
        T ≤ T+(20*N*N*N+60*N*N+47*N+7) :=Nat.le_add_right _ _
        _=220*(N+1)^3 :=by dsimp [T];ring

end NLARootSeedClipKrylov
end
