module


public import SpectralRegularisation.Implementation.RootAssemblyDiagonalShiftLoopWork

@[expose] public section


noncomputable section
namespace NLARootAssemblyShiftWrite
def word (n r c b:ℕ):=2*(n*r+c)+b

theorem word_injective {n r c b i j h:ℕ} (cc:c<n) (jj:j<n) (bb:b<2) (hh:h<2)
    (eq:word n r c b=word n i j h):r=i ∧ c=j ∧ b=h:=by
  dsimp [word] at eq
  have E:n*r+c=n*i+j:=by omega
  have rows:r=i:=by
    rcases lt_trichotomy r i with lt|same|gt
    · have nextRow : r + 1 ≤ i := Nat.succ_le_of_lt lt
      have low:=Nat.mul_le_mul_left n nextRow
      rw [Nat.mul_add,Nat.mul_one] at low
      omega
    · exact same
    · have nextRow : i + 1 ≤ r := Nat.succ_le_of_lt gt
      have low:=Nat.mul_le_mul_left n nextRow
      rw [Nat.mul_add,Nat.mul_one] at low
      omega
  subst i
  exact ⟨rfl,by omega,by omega⟩

theorem diag_word (n i b:ℕ):i*(2*(n+1))+b=word n i i b:=by unfold word;ring
theorem block_word (n r c b:ℕ):2*n*r+2*c+b=word n r c b:=by unfold word;ring

theorem diagonal_off {n d r c a:ℕ} (he:d≤n) (hr:r<d) (hc:c<d) (off:r≠c) (b:ℕ) (hb:b<2) :
    ∀ i,i<d → a+word n r c b≠a+i*(2*(n+1)) ∧ a+word n r c b≠a+i*(2*(n+1))+1:=by
  intro i hi
  have different (h:ℕ) (hh:h<2):a+word n r c b≠a+word n i i h:=by
    intro eq
    obtain ⟨rj,cj,_⟩:=word_injective (lt_of_lt_of_le hc he) (lt_of_lt_of_le hi he) hb hh (Nat.add_left_cancel eq)
    exact off (rj.trans cj.symm)
  constructor
  · have eq:i*(2*(n+1))=word n i i 0:=by simpa using diag_word n i 0
    rw [eq];exact different 0 (by decide)
  · rw [Nat.add_assoc,diag_word];exact different 1 (by decide)

end NLARootAssemblyShiftWrite

end
