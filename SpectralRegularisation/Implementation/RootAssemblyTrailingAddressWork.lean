module


public import SpectralRegularisation.Implementation.RootAssemblyDiagonalWordAddressWork
public import SpectralRegularisation.Implementation.RootAssemblyTrailingWriteArgsWork

@[expose] public section


noncomputable section
namespace NLARootAssemblyShiftWrite

theorem lower_addr {n m d:ℕ} (size:m+d=n) (base r c b:ℕ) :
    base+word n (m+r) (m+c) b=startWord n d base+word n r c b:=by
  have eq:n-d=m:=by omega
  unfold startWord word
  rw [eq]
  ring

theorem upper_frame {n m d r c b:ℕ} (size:m+d=n) (base:ℕ) (cr:c<n) (bb:b<2) (upper:r<m ∨ c<m) :
    ∀ i,i<d → base+word n r c b<startWord n d base+2*n*i ∨
      startWord n d base+2*n*i+2*d≤base+word n r c b:=by
  intro i hi
  have eq:n-d=m:=by omega
  have start:startWord n d base+2*n*i=base+2*(n*(m+i)+m):=by unfold startWord;rw [eq];ring
  rw [start]
  unfold word
  rcases lt_trichotomy r (m+i) with lt|same|gt
  · have rowbound:=Nat.mul_le_mul_left n (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at rowbound
    left;omega
  · have cc : c<m:=by omega
    subst r
    left;omega
  · have rowbound:=Nat.mul_le_mul_left n (Nat.succ_le_of_lt gt)
    rw [Nat.mul_succ] at rowbound
    right;omega

end NLARootAssemblyShiftWrite

end
