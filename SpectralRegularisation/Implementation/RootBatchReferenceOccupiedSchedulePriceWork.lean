module

public import SpectralRegularisation.Implementation.RootBatchReferenceObservedRecordScheduleWork
public import SpectralRegularisation.Implementation.RootBatchScheduledClockWork
public import SpectralRegularisation.Implementation.RootBatchDyadicTriangularWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.PrecisionGroups
  NLARootBatch.OccupiedGroups NLARootBatch.FinalQ NLARootBatch.TriangularPreparation NLARootBatch.ReferencePrecision
  NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector

theorem occupied_schedule_total {n : ℕ} (lev : Fin n→ℕ) (gs:ℕ→SelectedGroup) (fs:ℕ→ℕ→ℕ) (r lim:ℕ)
    (shape : ∀ g:Fin (groupCount lev),(gs g.val).size=groupSize lev g ∧ (gs g.val).height=height lev g)
    (schedule : ∀ g:Fin (groupCount lev),(gs g.val).rank≤(gs g.val).size ∧ (gs g.val).levelBits=2^groupLevel lev g ∧
      ∀ x∈groupNaturalFields,fs g.val x.1≤lim) :
    groupClockPrefix gs fs r (groupCount lev)≤groupCount lev*(15*(11*Nat.clog 2 (lim+1)+17)+43+400*(r+1)^2)+
      9000*(∑ i:Fin n,2^lev i) :=by
  classical
  let G:=groupCount lev
  have h:=scheduled_clock_total (fun g:Fin G=>gs g.val) r lim (fun g:Fin G=>fs g.val)
    (fun g=>(schedule g).2.2) (fun g=>(schedule g).1) (fun g=>by rw [(schedule g).2.1];exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))
  have mass : (∑ g:Fin G,((gs g.val).size+(gs g.val).height)*(gs g.val).levelBits)≤3*∑ i:Fin n,2^lev i:=by
    have ht:=dyadic_triangular_work (Finset.univ.image (groupLevel lev)) lev
    rw [Finset.sum_image (fun _ _ _ _ eq=>(group_level_injective lev) eq)] at ht
    have h2 : (∑ g:Fin G,height lev g*2^groupLevel lev g)≤2*∑ i:Fin n,2^lev i:=by simpa only [height] using ht
    have same:(∑ g:Fin G,((gs g.val).size+(gs g.val).height)*(gs g.val).levelBits)=
        ∑ g:Fin G,(groupSize lev g+height lev g)*2^groupLevel lev g:=by
      apply Finset.sum_congr rfl;intro g _;rw [(shape g).1,(shape g).2,(schedule g).2.1]
    rw [same];simp only [add_mul,Finset.sum_add_distrib,total_bit_precision]
    have widthSum : (∑ g:Fin G,groupSize lev g*2^groupLevel lev g)=∑ i:Fin n,2^lev i:=total_bit_precision lev
    omega
  have id:groupClockPrefix gs fs r G=∑ g:Fin G,((groupNaturalFields.map (fieldClock (fs g.val))).sum+43+(gs g.val).clock r):=by
    exact (Fin.sum_univ_eq_sum_range (fun j=>groupTick (gs j) (fs j) r) G).symm
  rw [id]
  nlinarith only [h,mass]

end NLARootBatch.ReferenceTransport
end
