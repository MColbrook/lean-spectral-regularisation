module

public import SpectralRegularisation.Implementation.RootBatchQRStartBucketWork
public import SpectralRegularisation.Implementation.RootBatchQRClearResidentTablesWork
public import SpectralRegularisation.Implementation.RootBatchQRAdvanceBankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient

def qrRestartBank:=sequenceProgram qrStartBucket qrClearPlanes

theorem restart_qr_bank {N b B : ℕ} (a : MachineState) (pc : a.pc=0) (dim : a.indices 178100=N) (bits : a.indices 178103=b)
    (positive : 1≤N) (budget : (2*N)^4≤2^b) (placement : QRPlanePlacement a N B) (mat : Bool→Bool→ℕ→ℕ→ℝ) :
    ∃ t f,execute qrRestartBank t a=some f ∧ Halted qrRestartBank f ∧ t≤40*N+12*b+100 ∧
      (∀ adj,QRTableSource f adj N 0 b (mat adj)) ∧ QRPlanePlacement f N B ∧ f.indices 31=a.indices 31 ∧
      (∀ x,x<B ∨ B+8*N≤x → f.memory x=a.memory x) ∧
      (∀ k,178103≤k → k<178210 → f.indices k=a.indices k) ∧
      (∀ k,178214≤k → f.indices k=a.indices k) :=by
  obtain ⟨g,start,hs,gm,rank,word,one,mesh,shift,radix,power,ix⟩:=start_qr_bucket a pc N b dim bits
  let c:={g with pc:=0}
  have live (k : ℕ) (lo : 178103≤k) (hi : k<178210) : c.indices k=a.indices k:=ix k hi (by omega) (by omega) (by omega)
  have cp : QRPlanePlacement c N B:=by
    refine ⟨?_,?_⟩
    · intro x y z;rw [←placement.pointers x y z];apply live <;> cases x <;> cases y <;> cases z <;> decide
    · change B+8*N≤g.indices 31;rw [ix _ (by decide) (by decide) (by decide) (by decide)];exact placement.room
  have n : c.indices 178100=N:=(ix _ (by decide) (by decide) (by decide) (by decide)).trans dim
  obtain ⟨u,f,clear,hc,ct,tabs,cap,mem,ii,rr⟩:=clear_qr_planes c rfl N b B n cp mat
  have pf : QRPlanePlacement f N B:=by
    refine ⟨?_,cap ▸ cp.room⟩
    intro x y z;rw [←cp.pointers x y z];apply ii;cases x <;> cases y <;> cases z <;> decide
  have after (adj : Bool) : QRTableSource f adj N 0 b (mat adj):=by
    refine ⟨(ii _ (by decide)).trans n,(ii _ (by decide)).trans rank,Nat.zero_le _,positive,budget,(ii _ (by decide)).trans word,
      (rr _ (by decide)).trans mesh,(rr _ (by decide)).trans shift,(rr _ (by decide)).trans radix,?_,?_,?_,?_,?_⟩
    · cases adj
      · exact (rr _ (by decide)).trans power
      · simpa [qrMatrixPort] using (rr 178144 (by decide)).trans one
    · intro p i hi k hk;cases adj <;> simp_all
    · intro p;cases adj
      · exact (Nat.add_le_add_left (Nat.zero_le N) _).trans ((pf.span false p true).trans pf.room)
      · exact (pf.span true p false).trans pf.room
    · intro p;cases adj
      · exact (pf.span false p false).trans pf.room
      · exact (Nat.add_le_add_left (Nat.zero_le N) _).trans ((pf.span true p true).trans pf.room)
    · intro p
      have ac : f.indices (qrActive adj p)=c.indices (qrActive adj p):=by apply ii;cases adj <;> cases p <;> decide
      have ex : f.indices (qrExtra adj p)=c.indices (qrExtra adj p):=by apply ii;cases adj <;> cases p <;> decide
      have tab : planeResident adj (26*(8*b)) N 0 (groupMantissa (8*b):ℤ) (qrEntryInt b (mat adj) p)
          (f.indices (qrExtra adj p)) (f.indices (qrActive adj p)) f.memory:=by rw [ex,ac];exact tabs (adj,p)
      cases adj <;> exact tab
  have run:=execute_sequence _ _ _ _ _ _ _ start hs clear
  have high : ∀ k,178214≤k → f.indices k=a.indices k:=by
    intro k hk;rw [ii _ (by omega)]
    change g.indices k=a.indices k
    apply execute_keeps_large_indices _ _ _ _ _ _ start <;> first | exact hk | (unfold programIndexWritesBelow;decide +kernel)
  refine ⟨_,_,run,halted_sequence _ _ _ hc,by omega,?_,⟨pf.pointers,pf.room⟩,
    cap.trans (ix _ (by decide) (by decide) (by decide) (by decide)),fun x hx=>(mem x hx).trans (congrFun gm x),
    fun k lo hi=>(ii k (by omega)).trans (live k lo hi),high⟩
  intro adj
  exact ⟨(after adj).dim,(after adj).rank,(after adj).small,(after adj).positive,(after adj).budget,(after adj).bits,
    (after adj).mesh,(after adj).shift,(after adj).radix,(after adj).power,(after adj).entries,(after adj).cols,(after adj).biases,(after adj).stored⟩
end NLARootBatch.Packed
end
