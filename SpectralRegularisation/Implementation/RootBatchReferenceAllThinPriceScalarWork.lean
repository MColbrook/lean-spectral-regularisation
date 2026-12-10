module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorPriceWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedOccupiedNumeratorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

theorem grouped_original_row_prices {n r l : ℕ} (D : SourceData n r l) (left : Bool) (levels : Fin n→ℕ) :
    let lev:=orderedLevel levels
    (∑ g : Fin (groupCount lev),∑ j∈Finset.range (groupSize lev g),rowPriceAt D left levels (runStart lev g+j))=
      ∑ i : Fin n,rowPrice D left levels i := by
  intro lev
  let equiv: (Σ g : Fin (groupCount lev),Fin (groupSize lev g)) ≃ Fin n :=
    Equiv.ofBijective (fun a=>column lev a.1 a.2) (columns_bijective lev (ordered_level_antitone levels))
  have total:=equiv.sum_comp (rowPrice D left levels)
  rw [Fintype.sum_sigma] at total
  apply Eq.trans _ total
  apply Finset.sum_congr rfl;intro g _
  rw [←Fin.sum_univ_eq_sum_range (fun j : ℕ=>rowPriceAt D left levels (runStart lev g+j)) (groupSize lev g)]
  apply Finset.sum_congr rfl;intro j _
  have bound : runStart lev g+j.val<n:=(column lev g j).isLt
  simp only [rowPriceAt,dif_pos bound]
  rfl

theorem directory_price_bound {n : ℕ} (level : Fin n→ℕ) (g : Fin (groupCount level)) :
    directoryReadPrice level g ≤ 165+33*n+22*2^groupLevel level g := by
  have ch (k : ℕ) : Nat.clog 2 (k+1)≤k+1:=Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h:=height_le_dimension level g
  have items:=height_run_start_size level g
  have pw : groupLevel level g≤2^groupLevel level g:=Nat.lt_two_pow_self.le
  have a:=ch (runStart level g);have c:=ch (groupSize level g);have d:=ch (2^groupLevel level g)
  have e:=ch (height level g);have f:=ch (groupLevel level g)
  unfold directoryReadPrice
  omega

theorem group_preprocess_scalar (n size w b cost rows : ℕ) (pos : 1≤size) (within : size≤n)
    (clock : cost≤165+33*n+22*b) :
    (15+cost+rows)+1+(9*b+56+2200*(size+1)*(w+1)^2+
      2*(size*w*(7*(26*b)+26)+4*size+w*(15*size+12)+34)+2)+1+(cost+6*b+3*size+103)
        ≤ rows+10000*(size*(w+1)^2+size*b*(w+1)+n) := by
  have hw : w≤size*w:=by simpa only [one_mul] using Nat.mul_le_mul_right w pos
  have h2 : w^2≤size*w^2:=by simpa only [one_mul] using Nat.mul_le_mul_right (w^2) pos
  have hb : b≤size*b:=by simpa only [one_mul] using Nat.mul_le_mul_right b pos
  ring_nf at *
  omega
end NLARootBatch.ReferenceTransport
end
