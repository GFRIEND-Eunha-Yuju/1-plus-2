import TripleRun1ThinBridge435
import PrincipalCell2G2ColumnBlock0000
import PrincipalCell2G2ColumnBlock0032
import PrincipalCell2G2ColumnBlock0064
import PrincipalCell2G2ColumnBlock0096
import PrincipalCell2G2ColumnBlock0128

namespace PrincipalCell2G2Column

open TripleRun1UniformColumn435 TripleRun1UniformExpr435 TripleScalarGrid435
open TripleRun1MaskedExpr435 TripleRun1MaskedAbel435 TripleRun1CachedExpr435
open Section4.IntervalArithmetic Section4Integration.PrimeMomentRounding
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem boundary_checked (k : ℕ) (h : k ∈ Finset.Icc 0 128) :
 GridEncloses precision (boundaryTable k) (maskedTermExpr 2 2 (173/4:ℚ) (347/8:ℚ) (567/64:ℚ) (689/64:ℚ) 128 k).value := by
 have hy : Section4Integration.Run1OwnedGroups.logY 2 = (245/16:ℚ) := by decide +kernel
 have hu : Section4Integration.Run1OwnedGroups.upper 2 2 = (1229/64:ℚ) := by decide +kernel
 have hb : Section4Integration.Run1CharacterParameters.logRight 2 = (347/8:ℚ) := by decide +kernel
 have hk := Finset.mem_Icc.mp h

 by_cases h0 : k ≤ 31
 · obtain ⟨cache, gaps, hd, hs, hh, hr⟩ := Block0000.rows k (Finset.mem_Icc.mpr ⟨by omega,h0⟩)
   exact TripleRun1ThinKernel435.term_enclosed (i:=2) (j:=2) (a:=(173/4:ℚ)) (b:=(347/8:ℚ)) (ql:=(567/64:ℚ)) (qu:=(689/64:ℚ)) (n:=128) (k:=k) hd hs hh (by simpa only [hy, hu, hb] using hr)

 by_cases h32 : k ≤ 63
 · obtain ⟨cache, gaps, hd, hs, hh, hr⟩ := Block0032.rows k (Finset.mem_Icc.mpr ⟨by omega,h32⟩)
   exact TripleRun1ThinKernel435.term_enclosed (i:=2) (j:=2) (a:=(173/4:ℚ)) (b:=(347/8:ℚ)) (ql:=(567/64:ℚ)) (qu:=(689/64:ℚ)) (n:=128) (k:=k) hd hs hh (by simpa only [hy, hu, hb] using hr)

 by_cases h64 : k ≤ 95
 · obtain ⟨cache, gaps, hd, hs, hh, hr⟩ := Block0064.rows k (Finset.mem_Icc.mpr ⟨by omega,h64⟩)
   exact TripleRun1ThinKernel435.term_enclosed (i:=2) (j:=2) (a:=(173/4:ℚ)) (b:=(347/8:ℚ)) (ql:=(567/64:ℚ)) (qu:=(689/64:ℚ)) (n:=128) (k:=k) hd hs hh (by simpa only [hy, hu, hb] using hr)

 by_cases h96 : k ≤ 127
 · obtain ⟨cache, gaps, hd, hs, hh, hr⟩ := Block0096.rows k (Finset.mem_Icc.mpr ⟨by omega,h96⟩)
   exact TripleRun1ThinKernel435.term_enclosed (i:=2) (j:=2) (a:=(173/4:ℚ)) (b:=(347/8:ℚ)) (ql:=(567/64:ℚ)) (qu:=(689/64:ℚ)) (n:=128) (k:=k) hd hs hh (by simpa only [hy, hu, hb] using hr)

 obtain ⟨cache, gaps, hd, hs, hh, hr⟩ := Block0128.rows k (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
 exact TripleRun1ThinKernel435.term_enclosed (i:=2) (j:=2) (a:=(173/4:ℚ)) (b:=(347/8:ℚ)) (ql:=(567/64:ℚ)) (qu:=(689/64:ℚ)) (n:=128) (k:=k) hd hs hh (by simpa only [hy, hu, hb] using hr)

theorem table_hi : (sumGrid 0 128 boundaryTable).hi = 2345347113231735956836 := by decide +kernel
def columnUpper : ℚ := 2345347113231735956836/1000000000000000000000000
theorem column_upper : maskedAbel 2 2 (173/4:ℚ) (347/8:ℚ) (567/64:ℚ) (689/64:ℚ) 128 ≤ (columnUpper:ℝ) := by
 have h := maskedAbel_le_enclosed_table (i:=2) (j:=2) (a:=(173/4:ℚ)) (b:=(347/8:ℚ))
   (ql:=(567/64:ℚ)) (qu:=(689/64:ℚ)) (n:=128) boundaryTable boundary_checked
 rw [table_hi] at h
 norm_num [columnUpper,precision] at h ⊢
 exact h
end PrincipalCell2G2Column
