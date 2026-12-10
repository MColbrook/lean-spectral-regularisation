module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryProductArgsWork
public import SpectralRegularisation.Implementation.SourceGramLayoutWork

@[expose] public section

/-! Input registers for the existing structured inverse. The program loads
the order, width, transformed matrix, generators and scratch address from
the actual persistent auxiliary bank. All seven instructions are charged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralInverse
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootGeneralAuxiliaryProduct

def inverseArgs : List Assignment := [
  .literal 30 0,.add 8000 128000 30,.add 8001 128032 30,.add 8002 128020 30,
  .add 8003 128030 30,.add 8004 128024 30,.add 8005 128031 30]

theorem inverse_arg_frame (s : MachineState) (i : ℕ) (hi : 8006 ≤ i) :
    (run inverseArgs s).indices i=s.indices i := by
  apply run_index_outside
  intro e he
  have cap : ∀ k ∈ inverseArgs, destination k < 8006 := by decide
  have := cap e he
  omega

theorem inverse_arg_values (s : MachineState) :
    NLASourceGramLayout.Inputs (bank s 0) (bank s 32) (bank s 20) (bank s 30) (bank s 24) (bank s 31)
      (run inverseArgs s) := by
  let t:=run inverseArgs s
  have eqs:=NLANaturalIndexSSA.run_equations inverseArgs (by decide) s
  have hz : t.indices 30=0 := eqs (.literal 30 0) (by decide)
  have cp (d k : ℕ) (hm : Assignment.add d (128000+k) 30 ∈ inverseArgs) :
      t.indices d=bank s k := by
    have he:=eqs _ hm
    change t.indices d=t.indices (128000+k)+t.indices 30 at he
    rw [hz,Nat.add_zero] at he
    exact he.trans (inverse_arg_frame s _ (by omega))
  exact ⟨cp 8000 0 (by decide),cp 8001 32 (by decide),cp 8002 20 (by decide),
    cp 8003 30 (by decide),cp 8004 24 (by decide),cp 8005 31 (by decide)⟩

end NLARootGeneralInverse
end
