module

public import SpectralRegularisation.Implementation.RootSeedHessenbergSetupWork
public import SpectralRegularisation.Implementation.RootSeedMatrixFrameWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation
open NLARootComplexPairMix NLARootSeedPairCoefficients NLARootSeedRowColumnMix

theorem column_call {seed s : MachineState} (baseRegister : ℕ)
    (hbase : 48000 ≤ baseRegister ∧ baseRegister ≤ 48009)
    (hc : Cache seed s) (hpc : s.pc=0)
    (p q : Fin (seed.indices 0)) (hp : seed.indices 20=p.val) (hq : seed.indices 21=q.val)
    (hpq : p ≠ q) :
    ∃f,
      execute (columnSetupProgram baseRegister) 6 s=some (columnSetupState baseRegister s) ∧
      Halted (columnSetupProgram baseRegister) (columnSetupState baseRegister s) ∧
      execute mixProgram (45*seed.indices 0+3) {columnSetupState baseRegister s with pc:=0}=some f ∧
      Halted mixProgram f ∧ Cache seed f ∧
      matrixWords f.memory (s.indices baseRegister) (seed.indices 0)=
        mixColumns p q (coefficients s.registers 60).transpose
          (matrixWords s.memory (s.indices baseRegister) (seed.indices 0)) ∧
      SpanFrame s f (s.indices baseRegister) (seed.indices 0) ∧
      (∀i, 48600 ≤ i → f.indices i=s.indices i) ∧
      (∀r, 10 ≤ r → f.registers r=s.registers r) := by
  obtain ⟨heS,hhS⟩:=columnSetup_execute baseRegister s hpc
  obtain ⟨hN,hA,hB,hD⟩:=column_setup_values baseRegister s hbase hc.zero hc.two
  have hN' : (columnSetupState baseRegister s).indices 0=seed.indices 0:=hN.trans hc.count
  have hA' : (columnSetupState baseRegister s).indices 15=s.indices baseRegister+2*p.val := by
    simpa only [hc.count,hc.first,hp] using hA
  have hB' : (columnSetupState baseRegister s).indices 16=s.indices baseRegister+2*q.val := by
    simpa only [hc.count,hc.second,hq] using hB
  have hD' : (columnSetupState baseRegister s).indices 17=2*seed.indices 0 := by
    simpa only [hc.count] using hD
  have hneq : p.val ≠ q.val:=fun heq => hpq (Fin.ext heq)
  have hsep : CellSeparated
      ((columnSetupState baseRegister s).indices 0) ((columnSetupState baseRegister s).indices 15)
      ((columnSetupState baseRegister s).indices 16) ((columnSetupState baseRegister s).indices 17) := by
    rw [hN',hA',hB',hD']
    exact column_cells_separated _ _ _ _ p.isLt q.isLt hneq
  obtain ⟨f,he,hh,hout⟩:=mixProgram_correct {columnSetupState baseRegister s with pc:=0} rfl hsep
  have hSetup:=column_setup_frame baseRegister s
  have hCache : Cache seed f:=hc.preserved (by
    intro i hi
    have hi' : i < 48500 := by unfold cacheIndex at hi;omega
    have hkeep := hSetup.2.2 i (by unfold cacheIndex at hi;omega)
      (by unfold cacheIndex at hi;omega) (by unfold cacheIndex at hi;omega)
      (by unfold cacheIndex at hi;omega) (by unfold cacheIndex at hi;omega)
    exact (hout.indices i (Or.inl hi')).trans hkeep)
  rw [hN'] at he
  have hWords:=mixed_columns (s := {columnSetupState baseRegister s with pc:=0}) (s.indices baseRegister) (seed.indices 0) p q hpq hN' hA' hB' hD' hout
  have hSpan:=column_mix_span (s := {columnSetupState baseRegister s with pc:=0}) (s.indices baseRegister) (seed.indices 0) p q hN' hA' hB' hD' hout
  refine ⟨f,heS,hhS,he,hh,hCache,hWords,hSpan,?_,?_⟩
  · intro i hi
    exact (hout.indices i (Or.inr (by omega))).trans
      (hSetup.2.2 i (by omega) (by omega) (by omega) (by omega) (by omega))
  · intro r hr
    exact (hout.registers r hr).trans (congrFun hSetup.2.1 r)

end NLARootSeedHessenbergPair
end
