module

public import SpectralRegularisation.Implementation.RootBatchReferenceMeasuredNearCoarseWork
public import SpectralRegularisation.Implementation.RootBatchReferenceAtlasTicketAddressesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
def atlasColumnWord(A D k q h j row beta off:ℕ):ℕ:=A+2*(row*D+((h*k+j)*q+beta))+off
def atlasColumnRegion(A D k q h j z:ℕ):Prop:=∃row:Fin D,∃b:Fin q,∃off:Fin 2,z=atlasColumnWord A D k q h j row b off
theorem word_digits {m a b x y:ℕ}(small:a<m)(small':b<m)(eq:x*m+a=y*m+b):x=y ∧ a=b:=by
  have ord {i j c c':ℕ}(inc:i<j)(lo:c<m):i*m+c<j*m+c':=by
    have d:=Nat.mul_le_mul_right m inc
    change (i+1)*m≤j*m at d
    rw [Nat.add_mul,Nat.one_mul] at d;omega
  have same:x=y:=by
    rcases lt_trichotomy x y with low|same|high
    · have no:=ord (c':=b) low small;omega
    · exact same
    · have no:=ord (c':=a) high small';omega
  exact ⟨same,by subst y;omega⟩
theorem column_word_unique {A D k q h j R b o h' j' R' b' o':ℕ}(lo:o<2)(hi:o'<2)
    (one:(h*k+j)*q+b<D)(two:(h'*k+j')*q+b'<D)(ab:b<q)(bb:b'<q)
    (eq:atlasColumnWord A D k q h j R b o=atlasColumnWord A D k q h' j' R' b' o'):
    R=R' ∧ h*k+j=h'*k+j' ∧ b=b':=by
  unfold atlasColumnWord at eq
  have e:R*D+((h*k+j)*q+b)=R'*D+((h'*k+j')*q+b'):=by omega
  obtain ⟨a,c⟩:=word_digits one two e
  exact ⟨a,word_digits ab bb c⟩
theorem atlas_column_separate {A D k q h j h' j' z:ℕ}(ca:(h*k+j)*q+q≤D)(cb:(h'*k+j')*q+q≤D)(unequal:h*k+j≠h'*k+j'):
    atlasColumnRegion A D k q h j z → ¬atlasColumnRegion A D k q h' j' z:=by
  rintro ⟨row,b,o,eq⟩ ⟨row',b',o',eq'⟩
  have t:=b.isLt;have s:=b'.isLt
  exact unequal (column_word_unique o.isLt o'.isLt (by omega) (by omega) t s (eq.symm.trans eq')).2.1
theorem atlas_column_room {A D k q h j z:ℕ}(ca:(h*k+j)*q+q≤D)(reg:atlasColumnRegion A D k q h j z):z<A+2*D^2:=by
  obtain ⟨row,b,off,rfl⟩:=reg
  have t:=b.isLt;have s:=off.isLt;have high:=Nat.mul_le_mul_right D row.isLt
  change (row.val+1)*D≤D*D at high
  rw [Nat.add_mul,Nat.one_mul] at high;unfold atlasColumnWord;rw [pow_two];omega
theorem distinct_near_taylor {A D W k q h i g j h' i' a b c label o v:ℕ}
    (off:o<2)(off':v<2)(beta:b<q)(gamma:c<q)(fine:(g*k+j)*q+a<W)
    (cols:(h*k+i)*q+b<D)(cols':(h'*k+i')*q+c<D):
    measuredPairAddress A D k q g j h i a b+o≠trueNearAddress A D W k q h' i' c label+v:=by
  intro eq
  change atlasColumnWord A D k q h i ((g*k+j)*q+a) b o=atlasColumnWord A D k q h' i' (W+label) c v at eq
  have same:=(column_word_unique off off' cols cols' beta gamma eq).1;omega
end NLARootBatch.MomentGeometry
end
