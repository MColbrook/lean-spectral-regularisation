module

public import SpectralRegularisation.Implementation.RootAssemblyMeasuredCommitGuardClockWork
public import SpectralRegularisation.Implementation.RootAssemblyMeasuredCommitPrecisionWork
public import SpectralRegularisation.Implementation.FFTClientReferencePencilLogWork

@[expose] public section
noncomputable section
namespace NLARootBatch.Gather
open NLARootLocalStagePotential NLARootIndividualReference NLARootBatch.Log.Pack NLARootBatch.Proxy
open NLAFFTClientReferenceCauchyPencilPairProgram NLAFFTClientReferencePencilLog NLAFFTClientReferenceScalarLog
def remainingSignedTariff (p:Parameters)(m r l k:ℕ):ℕ:=
  17*p.n+57*m+m*(11600*p.L+95*(r+l))+339+(248000*p.n*p.L+44)+1200*((k+2)^2+p.n*(k+2))+
  (2*(11*p.n+p.n*(7*fieldBits p+27)+29)+k*(16*p.n+37)+16*p.n+60)+(clock 32 p.n (k+1)+18)+
  (36*p.n+75)+measuredCommitExtra+30

def remainingSignedConstant:ℕ:= 600000+measuredCommitExtra+2*9^5*pairConstant
theorem remaining_signed_tariff_nat (p:Parameters)(m r l k:ℕ)(hm:m≤p.n)(hr:r≤p.n)(hl:l≤p.n):
    remainingSignedTariff p m r l k≤remainingSignedConstant*((p.n*m+p.n*(k+3)^3)*(p.L+1)^5):=by
  let n:=p.n
  let L:=p.L
  let Q:=n*m+n*(k+3)^3
  let Y:=Q*(L+1)^5
  have n1:1≤n:=by have:=p.order;dsimp only [n];omega
  have scal:1≤(L+1)^5:=one_le_pow₀ (by omega)
  have scalar:L+1≤(L+1)^5:=by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<L+1) (by decide : 1≤5)
  have k1:1≤(k+3)^3:=one_le_pow₀ (by omega)
  have kLB:k+2≤(k+3)^3:=by have H:=Nat.pow_le_pow_right (by omega : 0<k+3) (by decide : 1≤3);simp only [pow_one] at H;omega
  have ksq:(k+2)^2≤(k+3)^3:=(Nat.pow_le_pow_left (by omega : k+2≤k+3) 2).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have nq:n≤Q:=by dsimp only [Q];have h:=Nat.le_mul_of_pos_right n k1;omega
  have nqk:n*(k+2)≤Q:=by dsimp only [Q];have h:=Nat.mul_le_mul_left n kLB;omega
  have kk:(k+2)^2≤Q:=by dsimp only [Q];have h:=Nat.le_mul_of_pos_left ((k+3)^3) n1;omega
  have qy:Q≤Y:=Nat.le_mul_of_pos_right _ scal
  have ny:n≤Y:=nq.trans qy
  have ky:k≤Y:=by have h:=Nat.le_mul_of_pos_left (k+2) n1;omega
  have nk:n*k≤Y:=by have h:=Nat.mul_le_mul_left n (by omega : k≤k+2);omega
  have nm:n*m≤Y:=(by dsimp only [Q];omega : n*m≤Q).trans qy
  have mrl:m*r≤Y:=by rw [Nat.mul_comm];exact (Nat.mul_le_mul_right m hr).trans nm
  have mll:m*l≤Y:=by rw [Nat.mul_comm];exact (Nat.mul_le_mul_right m hl).trans nm
  have nL:n*(L+1)≤Y:=Nat.mul_le_mul nq scalar
  have mL:m*(L+1)≤Y:=(Nat.mul_le_mul_right _ hm).trans nL
  have y1:1≤Y:=n1.trans ny
  obtain ⟨hb,dg⟩:=signed_precision_charges p
  have fbit:n*fieldBits p≤100*Y:=by
    calc _ ≤ n*(100*(L+1)):=Nat.mul_le_mul_left _ hb
         _ =100*(n*(L+1)):=by ring
         _ ≤ _:=Nat.mul_le_mul_left _ nL
  have clk:clock 32 n (k+1)≤(2*9^5*pairConstant)*Y:=by
    apply (pair_clock_bound 32 n (k+1)).trans
    calc _ ≤pairConstant*(k+3)^3*(2*n*9^5*(L+1)^5):=by
           rw [show k+1+2=k+3 by omega];exact Nat.mul_le_mul_left _ dg
         _ = (2*9^5*pairConstant)*((n*(k+3)^3)*(L+1)^5):=by ring
         _ ≤_:=by dsimp only [Y,Q];gcongr;omega
  have guard:measuredCommitExtra≤measuredCommitExtra*Y:=Nat.le_mul_of_pos_right _ y1
  change _ ≤remainingSignedConstant*Y
  unfold remainingSignedTariff remainingSignedConstant
  change 17*n+57*m+m*(11600*L+95*(r+l))+339+(248000*n*L+44)+1200*((k+2)^2+n*(k+2))+(2*(11*n+n*(7*fieldBits p+27)+29)+k*(16*n+37)+16*n+60)+(clock 32 n (k+1)+18)+(36*n+75)+measuredCommitExtra+30≤_
  have hsq:=kk.trans qy
  have hnK:=nqk.trans qy
  nlinarith only [ny,hm,mrl,mll,nL,mL,y1,hsq,hnK,fbit,ky,nk,clk,guard]
end NLARootBatch.Gather
end
