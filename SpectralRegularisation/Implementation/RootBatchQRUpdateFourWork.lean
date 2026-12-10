module

public import SpectralRegularisation.Implementation.RootBatchQRNextPlaneWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def qrPlaneSequence : List QRPlaneKey→Program
  | []=>[.halt]
  | k::ks=>sequenceProgram (qrAppendPlane k.1 k.2) (qrPlaneSequence ks)
def qrFourPlanes : List QRPlaneKey:=[(false,false),(false,true),(true,false),(true,true)]
theorem qr_plane_sequence {a : MachineState} {N j b B : ℕ} {mat : Bool→Bool→ℕ→ℕ→ℝ}
    (book : QRAppendSet a N j b B mat) (ks : List QRPlaneKey) (unique : ks.Nodup) :
    ∀ (s : MachineState) (done : List QRPlaneKey),s.pc=0 → QRAppendProgress a s N j b B mat done →
      (∀ k∈ks,k∉done) → ∃ t f,execute (qrPlaneSequence ks) t s=some f ∧ Halted (qrPlaneSequence ks) f ∧
      t≤ks.length*(N*(7*(26*(8*b))+26)+13*N+30) ∧ QRAppendProgress a f N j b B mat (ks.reverse++done):=by
  induction ks with
  | nil=>
    intro s done pc prior _;exact ⟨0,s,rfl,by simp [qrPlaneSequence,Halted,pc],by simp,by simpa using prior⟩
  | cons k ks ih=>
    intro s done pc prior fresh
    have uq:=List.nodup_cons.mp unique
    obtain ⟨t,g,go,hh,ct,upd⟩:=next_stored_plane book prior pc k (fresh k (by simp))
    let c:={g with pc:=0}
    have cg : QRAppendProgress a c N j b B mat (k::done):=⟨upd.top,upd.high,upd.re,upd.outside,upd.tables⟩
    have other (z : QRPlaneKey) (hz : z∈ks) : z∉k::done:=by
      simp only [List.mem_cons,not_or];exact ⟨fun eq=>uq.1 (eq ▸ hz),fresh z (by simp [hz])⟩
    obtain ⟨u,f,ex,hf,cu,res⟩:=ih uq.2 c (k::done) rfl cg other
    refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hh ex,halted_sequence _ _ _ hf,?_,?_⟩
    · rw [List.length_cons,Nat.add_mul,one_mul];omega
    · have ret : QRAppendProgress a f N j b B mat ((k::ks).reverse++done):=by
        simpa [List.reverse_cons,List.append_assoc] using res
      exact ⟨ret.top,ret.high,ret.re,ret.outside,ret.tables⟩
theorem append_all_qr_planes {N j b B : ℕ} (a : MachineState) (pc : a.pc=0) (mat : Bool→Bool→ℕ→ℕ→ℝ)
    (book : QRAppendSet a N j b B mat) :
    ∃ t f,execute (qrPlaneSequence qrFourPlanes) t a=some f ∧ Halted (qrPlaneSequence qrFourPlanes) f ∧
      t≤4*(N*(7*(26*(8*b))+26)+13*N+30) ∧
      (∀ k,qrPlaneData a k N (j+1) b mat f.memory) ∧ f.indices 31=a.indices 31 ∧
      (∀ k,178100≤k → f.indices k=a.indices k) ∧ (∀ k,178100≤k → f.registers k=a.registers k) ∧
      (∀ x,x<a.indices 31 → (x<B ∨ B+8*N≤x) → f.memory x=a.memory x):=by
  obtain ⟨t,f,go,hh,ct,prog⟩:=qr_plane_sequence book qrFourPlanes (by decide) a [] pc book.initial (by simp)
  refine ⟨t,f,go,hh,ct,?_,prog.top,prog.high,prog.re,prog.outside⟩
  intro k;have incl : k∈qrFourPlanes.reverse++[]:=by rcases k with ⟨i,p⟩;cases i <;> cases p <;> decide
  simpa only [if_pos incl] using prog.tables k
end NLARootBatch.Packed
end
