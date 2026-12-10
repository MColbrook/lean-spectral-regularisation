module

public import SpectralRegularisation.Implementation.RootRecursionGlobalWordsWork

@[expose] public section

/-! The actual recursion precision/address/word caps have polynomial logarithm
in the original input size. These bounds concern proof-only integers; no log,
rank or power opcode is introduced. Coarse absolute constants are intentional.
The whole charged recursive execution theorem is a separate composition. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursionLogSize
open NLARootRecursionGlobalWords NLARootRecursionConcreteAllocation
  NLARootRecursionGlobalProfile NLARootRecursionAddressEnvelope
  NLARootRecursionPrecisionEnvelope NLARootRecursionSize

def inputLog (n bits arena : ℕ) : ℕ := Nat.clog 2 (n+bits+arena+3)+1

theorem input_log_positive (n bits arena : ℕ) : 1≤ inputLog n bits arena := by
  dsimp only [inputLog]
  omega

theorem input_logs (n bits arena : ℕ) :
    Nat.clog 2 n≤ inputLog n bits arena ∧
    Nat.clog 2 (n+1)≤ inputLog n bits arena ∧
    Nat.clog 2 (n+3)≤ inputLog n bits arena ∧
    Nat.clog 2 (bits+n+2)≤ inputLog n bits arena ∧
    Nat.clog 2 (arena+1)≤ inputLog n bits arena := by
  have h0:=Nat.clog_mono_right 2 (show n≤n+bits+arena+3 by omega)
  have h1:=Nat.clog_mono_right 2 (show n+1≤n+bits+arena+3 by omega)
  have h3:=Nat.clog_mono_right 2 (show n+3≤n+bits+arena+3 by omega)
  have hb:=Nat.clog_mono_right 2 (show bits+n+2≤n+bits+arena+3 by omega)
  have ha:=Nat.clog_mono_right 2 (show arena+1≤n+bits+arena+3 by omega)
  dsimp only [inputLog]
  omega

theorem rank_input_log (n bits arena : ℕ) : depthRank n≤250*inputLog n bits arena := by
  have hr:=rank_le_log n
  have hn:=(input_logs n bits arena).1
  have hL:=input_log_positive n bits arena
  omega

theorem precision_cap_positive (n bits : ℕ) : 0<precisionCap n bits := by
  dsimp only [precisionCap,requestCap]
  have h:=multiplier_pos n
  positivity

theorem precision_cap_log (n bits : ℕ) :
    Nat.clog 2 (precisionCap n bits)≤(depthRank n+1)*(10+2*Nat.clog 2 (n+1))+
      Nat.clog 2 (bits+n+2) := by
  have h1:=clog_product ((precisionMultiplier n)^(depthRank n+1)) (bits+n+2)
  have h2:=clog_power (precisionMultiplier n) (depthRank n+1)
  have h3:=Nat.mul_le_mul_left (depthRank n+1) (multiplier_clog n)
  dsimp only [precisionCap,requestCap]
  omega

theorem precision_plus_log (n bits : ℕ) :
    Nat.clog 2 (precisionCap n bits+1)≤Nat.clog 2 (precisionCap n bits)+1 ∧
    Nat.clog 2 (precisionCap n bits+9)≤Nat.clog 2 (precisionCap n bits)+4 := by
  have hp:=precision_cap_positive n bits
  have h1:=Nat.clog_mono_right 2 (show precisionCap n bits+1≤2*precisionCap n bits by omega)
  have h9:=Nat.clog_mono_right 2 (show precisionCap n bits+9≤16*precisionCap n bits by omega)
  have hp1:=clog_product 2 (precisionCap n bits)
  have hp9:=clog_product 16 (precisionCap n bits)
  have h2 : Nat.clog 2 2≤1 := Nat.clog_le_of_le_pow (by norm_num)
  have h16 : Nat.clog 2 16≤4 := Nat.clog_le_of_le_pow (by norm_num)
  omega

theorem precision_input_log (n bits arena : ℕ) :
    Nat.clog 2 (precisionCap n bits)≤4000*(inputLog n bits arena)^2 := by
  have h:=precision_cap_log n bits
  have hRank:=rank_input_log n bits arena
  have hN:=(input_logs n bits arena).2.1
  have hB:=(input_logs n bits arena).2.2.2.1
  have hL:=input_log_positive n bits arena
  have hr : depthRank n+1≤251*inputLog n bits arena := by omega
  have hs : 10+2*Nat.clog 2 (n+1)≤12*inputLog n bits arena := by omega
  have hProd:=Nat.mul_le_mul hr hs
  have hSquare:=Nat.mul_le_mul_left (inputLog n bits arena) hL
  nlinarith only [h,hB,hProd,hSquare]

theorem growth_product (n bits : ℕ) :
    growth n bits≤2^24*(n+1)^3*(precisionCap n bits+1) := by
  have hx : 0<(n+1)^3 := pow_pos (by omega) 3
  have hxp:=Nat.mul_le_mul_right (precisionCap n bits) (show 1≤(n+1)^3 by omega)
  dsimp only [growth]
  norm_num
  nlinarith only [hx,hxp]

theorem growth_log (n bits : ℕ) :
    Nat.clog 2 (growth n bits)≤24+3*Nat.clog 2 (n+1)+Nat.clog 2 (precisionCap n bits+1) := by
  have h0:=Nat.clog_mono_right 2 (growth_product n bits)
  have h1:=clog_product (2^24*(n+1)^3) (precisionCap n bits+1)
  have h2:=clog_product (2^24) ((n+1)^3)
  have h3:=clog_power (n+1) 3
  have h24 : Nat.clog 2 (2^24)≤24 := Nat.clog_le_of_le_pow (by omega)
  omega

theorem growth_input_log (n bits arena : ℕ) :
    Nat.clog 2 (growth n bits)≤5000*(inputLog n bits arena)^2 := by
  have h:=growth_log n bits
  have hP:=precision_input_log n bits arena
  have hPlus:=(precision_plus_log n bits).1
  have hN:=(input_logs n bits arena).2.1
  have hL:=input_log_positive n bits arena
  have hSquare:=Nat.mul_le_mul_left (inputLog n bits arena) hL
  nlinarith only [h,hP,hPlus,hN,hSquare,hL]

theorem cubic_log_arithmetic (L A R G target : ℕ)
    (h : target≤A+R*G) (hA : A≤L) (hRank : R≤250*L)
    (hGrowth : G≤5000*L^2) (hL : 1≤L) : target≤2000000*L^3 := by
  have hProd:=Nat.mul_le_mul hRank hGrowth
  have h13 : L≤L^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hL (by decide : 1≤3)
  nlinarith only [h,hA,hProd,h13]

theorem simple_cap_log (G A R : ℕ) :
    Nat.clog 2 (arenaCap 1 G A 0 R)≤Nat.clog 2 (A+1)+R*Nat.clog 2 G := by
  simpa only [Nat.zero_mul,Nat.add_zero] using cap_clog 1 G A 0 R

theorem address_input_log (n bits arena : ℕ) :
    Nat.clog 2 (addressCap n bits arena)≤2000000*(inputLog n bits arena)^3 := by
  have h:=simple_cap_log (growth n bits) arena (depthRank n)
  have hA:=(input_logs n bits arena).2.2.2.2
  have hRank:=rank_input_log n bits arena
  have hGrowth:=growth_input_log n bits arena
  have hL:=input_log_positive n bits arena
  exact cubic_log_arithmetic _ _ _ _ _ h hA hRank hGrowth hL

theorem address_positive (n bits arena : ℕ) : 0<addressCap n bits arena := by
  exact cap_positive 1 (growth n bits) arena 0 (depthRank n) (by decide) (growth_positive n bits)

theorem address_plus_log (n bits arena : ℕ) :
    Nat.clog 2 (addressCap n bits arena+1)≤Nat.clog 2 (addressCap n bits arena)+1 := by
  have hp:=address_positive n bits arena
  have h1:=Nat.clog_mono_right 2 (show addressCap n bits arena+1≤2*addressCap n bits arena by omega)
  have h2:=clog_product 2 (addressCap n bits arena)
  have hTwo : Nat.clog 2 2≤1 := Nat.clog_le_of_le_pow (by norm_num)
  omega

theorem word_product (n bits arena : ℕ) :
    wordCap n bits arena+1≤1024*(precisionCap n bits+1)*(addressCap n bits arena+1)*(n+1) := by
  have hPair : precisionCap n bits+addressCap n bits arena+n+1≤
      (precisionCap n bits+1)*(addressCap n bits arena+1)*(n+1) := by
    nlinarith [Nat.zero_le (precisionCap n bits*addressCap n bits arena),
      Nat.zero_le (precisionCap n bits*n),Nat.zero_le (addressCap n bits arena*n),
      Nat.zero_le (precisionCap n bits*addressCap n bits arena*n)]
  have hLarge : precisionCap n bits+addressCap n bits arena+n+1001≤
      1024*(precisionCap n bits+addressCap n bits arena+n+1) := by omega
  have hMul:=Nat.mul_le_mul_left 1024 hPair
  dsimp only [wordCap]
  nlinarith only [hLarge,hMul]

theorem word_log (n bits arena : ℕ) :
    Nat.clog 2 (wordCap n bits arena+1)≤10+Nat.clog 2 (precisionCap n bits+1)+
      Nat.clog 2 (addressCap n bits arena+1)+Nat.clog 2 (n+1) := by
  have h0:=Nat.clog_mono_right 2 (word_product n bits arena)
  have h1:=clog_product (1024*(precisionCap n bits+1)*(addressCap n bits arena+1)) (n+1)
  have h2:=clog_product (1024*(precisionCap n bits+1)) (addressCap n bits arena+1)
  have h3:=clog_product 1024 (precisionCap n bits+1)
  have h1024 : Nat.clog 2 1024≤10 := Nat.clog_le_of_le_pow (by norm_num)
  omega

theorem global_scale_input_log (n bits arena : ℕ) :
    globalScale n bits arena≤10000000*(inputLog n bits arena)^3 := by
  have hWord:=word_log n bits arena
  have hP:=precision_input_log n bits arena
  have hPlus:=precision_plus_log n bits
  have hA:=address_input_log n bits arena
  have hAPlus:=address_plus_log n bits arena
  have hN1:=(input_logs n bits arena).2.1
  have hN3:=(input_logs n bits arena).2.2.1
  have hL:=input_log_positive n bits arena
  have h13 : inputLog n bits arena≤(inputLog n bits arena)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hL (by decide : 1≤3)
  have h23 : (inputLog n bits arena)^2≤(inputLog n bits arena)^3 :=
    Nat.pow_le_pow_right hL (by decide)
  have hOne : 1≤(inputLog n bits arena)^3 := by
    simpa only [one_pow] using Nat.pow_le_pow_left hL 3
  dsimp only [globalScale]
  nlinarith only [hWord,hP,hPlus.1,hPlus.2,hA,hAPlus,hN1,hN3,h13,h23,hOne]

end NLARootRecursionLogSize
end
