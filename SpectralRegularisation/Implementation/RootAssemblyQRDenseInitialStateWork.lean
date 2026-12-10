module

public import SpectralRegularisation.Implementation.RootAssemblyQRDenseReserveWork
public import SpectralRegularisation.Implementation.RootAssemblyQRDenseBankStateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation

theorem reserve_empty_factors (s:MachineState) (n:ℕ) (pc:s.pc=0) (dim:s.indices 178100=n):
    ∃ (t:ℕ) (f:MachineState),execute reserveDenseFactors t s=some f ∧ Halted reserveDenseFactors f ∧
      t≤8*(n*n)+14 ∧ f.indices 178101=0 ∧ f.indices 178100=n ∧
      DenseFactors (0:Matrix (Fin n) (Fin 0) ℂ) (0:Matrix (Fin 0) (Fin 0) ℂ) f ∧
      f.indices 178110=s.indices 31 ∧ f.indices 178111=s.indices 31+denseSize n ∧
      f.indices 31=s.indices 31+denseSize n+denseSize n ∧
      (∀ a:ℕ,a<s.indices 31 → f.memory a=s.memory a) ∧
      (∀ (i : ℕ), 95 ≤ i → i≠178101 → i≠178110 → i≠178111 → f.indices i=s.indices i):=by
  obtain ⟨t,f,run,halt,price,qp,rp,fp,rank,words,mem,idx,_⟩:=reserve_dense_factors s n pc dim
  refine ⟨t,f,run,halt,price,rank,(idx _ (by decide) (by decide) (by decide) (by decide)).trans dim,?_,qp,rp,fp,?_,idx⟩
  · refine ⟨Nat.zero_le _,by rw [qp,rp],by rw [rp,fp],fun _ j=>Fin.elim0 j,fun i _=>Fin.elim0 i,?_⟩
    intro i j _
    have hb:=dense_cell_end j.isLt i.isLt
    apply Complex.ext
    · change f.memory (f.indices 178111+denseOffset n j.val i.val)=0
      rw [rp,words _ (by omega)]
    · change f.memory (f.indices 178111+denseOffset n j.val i.val+1)=0
      rw [rp,Nat.add_assoc,words _ (by omega)]
  · intro a ha
    exact mem _ (Or.inl (by omega))
end NLARootMixedQR
end
