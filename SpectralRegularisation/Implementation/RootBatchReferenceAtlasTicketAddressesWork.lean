module

public import SpectralRegularisation.Implementation.RootBatchReferenceVisitStoredTaylorTicketWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction
theorem measured_address_in_arena {A D k q g j h i l b :ℕ}
    (row:(g*k+j)*q+l<D)(col:(h*k+i)*q+b<D):
    measuredPairAddress A D k q g j h i l b+2≤A+2*D^2:=by
  have high:=Nat.mul_le_mul_right D row
  change ((g*k+j)*q+l+1)*D≤D*D at high
  rw [Nat.add_mul,Nat.one_mul] at high
  unfold measuredPairAddress;rw [pow_two];omega
theorem unequal_pair_word {A D k q g j h i l b g' j' h' i' l' b' u v:ℕ}
    (ac:l<q)(bc:b<q)(ac':l'<q)(bc':b'<q)(col:(h*k+i)*q+b<D)(col':(h'*k+i')*q+b'<D)
    (diff:g*k+j≠g'*k+j' ∨ h*k+i≠h'*k+i')(lo:u<2)(hi:v<2):
    measuredPairAddress A D k q g j h i l b+u≠measuredPairAddress A D k q g' j' h' i' l' b'+v:=by
  intro same
  unfold measuredPairAddress at same
  have eq:((g*k+j)*q+l)*D+((h*k+i)*q+b)=((g'*k+j')*q+l')*D+((h'*k+i')*q+b'):=by omega
  have unique {m x y a b:ℕ}(one:a<m)(two:b<m)(e:x*m+a=y*m+b):x=y ∧ a=b:=by
    have ord {i j c c':ℕ}(less:i<j)(small:c<m):i*m+c<j*m+c':=by
      have v:=Nat.mul_le_mul_right m less
      change (i+1)*m≤j*m at v
      rw [Nat.add_mul,Nat.one_mul] at v
      omega
    have same:x=y:=by
      rcases lt_trichotomy x y with low|equal|high
      · have no:=ord (c':=b) low one;omega
      · exact equal
      · have no:=ord (c':=a) high two;omega
    exact ⟨same,by subst y;omega⟩
  obtain ⟨row,colEq⟩:=unique col col' eq
  exact diff.elim (fun no=>no (unique ac ac' row).1) (fun no=>no (unique bc bc' colEq).1)
theorem ActivePairControls.visit {a f:MachineState}{side:Bool}{k q dir h i g B E cols rows inv:ℕ}
    (v:ActivePairControls a side k q dir h i g B E cols rows inv)
    (frame:∀z,visitTicketKept z → f.indices z=a.indices z):ActivePairControls f side k q dir h i g B E cols rows inv:=by
  exact ⟨(frame _ (by decide +kernel)).trans v.dimension,(frame _ (by decide +kernel)).trans v.liveDimension,
    (frame _ (by decide +kernel)).trans v.features,(frame _ (by cases side <;> decide +kernel)).trans v.directory,
    (frame _ (by decide +kernel)).trans v.coarseLevel,(frame _ (by decide +kernel)).trans v.coarseRank,
    (frame _ (by decide +kernel)).trans v.fineLevel,(frame _ (by decide +kernel)).trans v.Fbase,
    (frame _ (by decide +kernel)).trans v.Pbase,(frame _ (by decide +kernel)).trans v.stride,
    (frame _ (by decide +kernel)).trans v.colCount,(frame _ (by decide +kernel)).trans v.rowCount,
    (frame _ (by decide +kernel)).trans v.inverse⟩
end NLARootBatch.MomentGeometry
end
