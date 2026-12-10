module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetBlockPartitionWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetScanWritesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
structure LocalEntry where
  groupRow : ℕ
  groupColumn : ℕ
  row : ℕ
  col : ℕ
def LocalEntry.valid(e:LocalEntry)(G cap:ℕ):Prop:=
  e.groupRow≤G ∧ e.groupColumn≤G ∧ e.row<localBlockSize G cap e.groupRow ∧ e.col<localBlockSize G cap e.groupColumn
def localCoordinate(cap g i:ℕ):ℕ:=g*cap+i
def localWord(out G cap:ℕ)(e:LocalEntry):ℕ:=out+2*(localCoordinate cap e.groupRow e.row*(G*cap+1)+localCoordinate cap e.groupColumn e.col)
theorem local_coordinate_fits {G cap g i:ℕ}(bound:g≤G)(within:i<localBlockSize G cap g):localCoordinate cap g i<G*cap+1:=by
  by_cases eq:g=G
  · subst g;simp [localBlockSize] at within;unfold localCoordinate;omega
  · have low:g<G:=by omega
    have smaller:=local_block_separate low le_rfl within
    change g*cap+i<G*cap at smaller;unfold localCoordinate;omega
theorem local_coordinate_inj {G cap a b i j:ℕ}(aFit:a≤G)(bFit:b≤G)(ia:i<localBlockSize G cap a)(jb:j<localBlockSize G cap b)
    (word:localCoordinate cap a i=localCoordinate cap b j):a=b ∧ i=j:=by
  have eq:a=b:=by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have lim:=local_block_separate lt bFit ia;change a*cap+i<b*cap at lim;unfold localCoordinate at word;omega
    · have lim:=local_block_separate gt aFit jb;change b*cap+j<a*cap at lim;unfold localCoordinate at word;omega
  subst b;exact ⟨rfl,Nat.add_left_cancel word⟩
theorem local_word_separate {G cap out:ℕ}{e e':LocalEntry}(v:e.valid G cap)(v':e'.valid G cap)(ne:e≠e'):
    localWord out G cap e+2≤localWord out G cap e' ∨ localWord out G cap e'+2≤localWord out G cap e:=by
  let width:=G*cap+1
  let rr:=localCoordinate cap e.groupRow e.row
  let ss:=localCoordinate cap e'.groupRow e'.row
  let cc:=localCoordinate cap e.groupColumn e.col
  let dd:=localCoordinate cap e'.groupColumn e'.col
  have cFit:cc<width:=local_coordinate_fits v.2.1 v.2.2.2
  have dFit:dd<width:=local_coordinate_fits v'.2.1 v'.2.2.2
  change out+2*(rr*width+cc)+2≤out+2*(ss*width+dd) ∨ out+2*(ss*width+dd)+2≤out+2*(rr*width+cc)
  rcases lt_trichotomy rr ss with before|same|after
  · have le:=Nat.mul_le_mul_right width before;rw [Nat.succ_mul] at le;omega
  · have rEq:=local_coordinate_inj v.1 v'.1 v.2.2.1 v'.2.2.1 same
    have different:cc≠dd:=by
      intro sameCol;obtain ⟨cg,cj⟩:=local_coordinate_inj v.2.1 v'.2.1 v.2.2.2 v'.2.2.2 sameCol
      exact ne (by cases e;cases e';simp_all [LocalEntry.mk.injEq])
    rw [same];omega
  · have le:=Nat.mul_le_mul_right width after;rw [Nat.succ_mul] at le;omega
theorem local_word_extent {G cap out:ℕ}{e:LocalEntry}(v:e.valid G cap):
    out≤localWord out G cap e ∧ localWord out G cap e+2≤out+2*(G*cap+1)^2:=by
  let m:=G*cap+1
  have r:=local_coordinate_fits v.1 v.2.2.1
  have c:=local_coordinate_fits v.2.1 v.2.2.2
  have lb:=Nat.mul_le_mul_right m r;rw [Nat.succ_mul] at lb
  change _≤_ ∧ out+2*(localCoordinate cap e.groupRow e.row*m+localCoordinate cap e.groupColumn e.col)+2≤out+2*m^2
  unfold localWord;rw [pow_two];change localCoordinate cap e.groupColumn e.col<m at c
  change localCoordinate cap e.groupRow e.row*m+m≤m*m at lb
  omega
end NLARootBatch.LocalTarget
end
