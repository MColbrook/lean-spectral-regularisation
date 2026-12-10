module


public import SpectralRegularisation.Implementation.RootAssemblyPrivateChildStartWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPrivateDescent
open DeterministicSpectralRegularisation NLARootAssemblyPrivateArena NLARootAssemblyPrivateEntry
  NLARealRegisterFrames

theorem Holds.trans {l : Fin 4} {a : ℕ} {u v w : MachineState}
    (h : Holds l a u v) (g : Holds l a v w) : Holds l a u w :=
  ⟨fun i=>(g.memory i).trans (h.memory i),fun i=>(g.indices i).trans (h.indices i),
    fun i=>(g.reals i).trans (h.reals i)⟩

theorem run_private (l : Fin 4) (a : ℕ) {orig : ℕ→ℝ} (p : Program)
    (s phy out : MachineState) (ticks : ℕ)
    (h : Sim l (a+l.val) orig s phy) (ex : execute p ticks s=some out) (halt : Halted p out) :
    ∃ f,execute (instructions l 0 p) (3*ticks) phy=some f ∧ Halted (instructions l 0 p) f ∧
      Sim l (a+l.val) phy.memory out f ∧ ∀ k : Fin 4,k≠l → Holds k a phy f := by
  have pre : Sim l (a+l.val) phy.memory s phy:={h with outside:=fun _ _=>rfl}
  obtain ⟨f,ef,hf⟩:=simulate_execute l p ticks s phy out pre ex
  refine ⟨f,ef,simulate_halted l p out f hf halt,hf,?_⟩
  intro k ne
  exact ⟨fun i=>hf.outside _ (fun j=>(different_class k l ne a i j).symm),
    fun i=>execute_keeps_index _ _ _ phy f (indexFrame l k ne.symm p 0 i) ef,
    fun i=>execute_keeps_real _ _ _ phy f (realFrame l k ne.symm p 0 i) ef⟩

theorem clean_initial (n : ℕ) (A : CMatrix n) (δ : ℝ) (u : MachineState)
    (h : Sim 0 (NLALiteralInputCopy.length n) (initialState n A δ).memory
      (initialState n A δ) {u with pc:=0})
    (reg : ∀ k : Fin 4,k≠0 → ∀ i,u.indices (bank k i)=0 ∧ u.registers (bank k i)=0)
    (k : Fin 4) (hk : k≠0) : Clean k (NLALiteralInputCopy.length n) u := by
  refine ⟨?_,fun i=>(reg k hk i).1,fun i=>(reg k hk i).2⟩
  intro i
  have fr:=h.outside (NLALiteralInputCopy.length n+k.val+4*i) (fun j=>by
    simpa using different_class 0 k hk.symm (NLALiteralInputCopy.length n) j i)
  exact fr.trans (NLALiteralInputCopy.initial_beyond n A δ _ (by omega))

end NLARootAssemblyPrivateDescent
end
