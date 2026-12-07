import Section4Integration.CubicSourceTriples

/-! The finite cutoff classifier is source-rebased into this exact cubic import
context because the two separately accepted parents have unequal imported
LowerCounting artifacts. Namespace-only rename avoids duplicate declarations
when the original cutoff package is imported elsewhere. No cutoff, source
cell, inequality, constant, proof body or failed family is changed. -/

/-!
Exact finite classification of the original paper cutoff condition.
The all-cell assertion is FALSE. The real bridge is in PaperTripleCutoffs.
No analytic budget or triple-sum decomposition is supplied by this module.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
namespace Section4Integration.ClassifiedCutoffs
open Section4 Section4.Strategy

def checkValues (c : Cell) (s : SourceStrategy) : Bool :=
  decide (c.hi * s.stepDen ≤ 3 * s.yIndex * s.stepNum * endpointScale)

def check (e : Entry) : Bool := checkValues e.cell e.strategy

def passingEntries : List Entry := paperStrategies.filter check

def failingEntries : List Entry := paperStrategies.filter (fun e => !check e)

def passingCells : List Cell := passingEntries.map Entry.cell

def failingCells : List Cell := failingEntries.map Entry.cell

def failureIndices : List Nat :=
  (paperStrategies.zipIdx.filter (fun p => !check p.1)).map Prod.snd

def expectedFailureIndices : List Nat :=
  [1497, 1500, 1503, 1506, 1540, 1541, 1543, 1544, 1546, 1547, 1549, 1550, 1552, 1553, 1555, 1556, 1558, 1559, 1561, 1562,
    1564, 1565, 1567, 1568, 1570, 1571, 1650, 1653, 1656, 1659, 1662, 1725, 1726, 1727, 1728, 1729, 1730, 1731, 1732, 1733,
    1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753,
    1754, 1755, 1756, 1757, 1758, 1759, 1760, 1761, 1762, 1763, 1764, 1765, 1766, 1767, 1768, 1769, 1770, 1771, 1772, 1773,
    1774, 1775, 1776, 1777, 1778, 1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793,
    1794, 1795, 1796, 1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807, 1808, 1809, 1810, 1811, 1812, 1813,
    1814, 1815, 1816, 1817, 1818, 1819, 1820, 1821, 1822, 1823, 1824, 1825, 1826, 1827, 1828, 1829, 1830, 1831, 1832, 1833,
    1834, 1835, 1836, 1837, 1838, 1839, 1840, 1841, 1842, 1843, 1844, 1845, 1846, 1847, 1848, 1849, 1850, 1851, 1852, 1853,
    1854, 1855, 1856, 1857, 1858, 1859, 1860, 1861, 1862, 1863, 1864, 1865, 1866, 1867, 1868, 1869, 1870, 1871, 1872, 1873,
    1874, 1875, 1876, 1877, 1878, 1879, 1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891, 1892, 1893,
    1894, 1895, 1896, 1897, 1898, 1899, 1900, 1901, 1902, 1903, 1904, 1905, 1906, 1907, 1908, 1909, 1910, 1911, 1912, 1913,
    1914, 1915, 1916, 1917, 1918, 1919, 1920, 1921, 1922, 1923, 1924, 1925, 1926, 1927, 1928, 1929, 1930, 1931, 1932, 1933,
    1934, 1935, 1936, 1937, 1938, 1939, 1940, 1941, 1942, 1943, 1944, 1945, 1946, 1947, 1948, 1949, 1950, 1951, 1952, 1953,
    1954, 1955, 1956, 1957, 1958, 1959, 1960, 1961, 1962, 1963, 1964, 1965, 1966, 1967, 1968, 1969, 1970, 1971, 1972, 1973,
    1974, 1975, 1976, 1977, 1978, 1979, 1980, 1981, 1982, 1983, 1984, 1985, 1986, 1987, 1988, 1989, 1990, 1991, 1992, 1993,
    1994, 1995, 1996, 1997, 1998, 1999, 2000, 2001, 2002, 2003, 2004, 2005, 2006, 2007, 2008, 2009, 2010, 2011, 2012, 2013,
    2014, 2015, 2016, 2017, 2018]

/-- A checked nondegenerate chain is ordered by its lower endpoints. -/
theorem checkChain_lower (cs : List Cell) (start finish : Nat)
    (hc : checkChain cs start finish = true) (c : Cell) (hm : c ∈ cs) :
    start ≤ c.lo := by
  induction cs generalizing start with
  | nil => simp at hm
  | cons a cs ih =>
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have ht := ih a.hi hc.2 hm
      omega

/-- Reuse the frozen chain certificate rather than quadratic duplicate search. -/
theorem checkChain_nodup (cs : List Cell) (start finish : Nat)
    (hc : checkChain cs start finish = true) : cs.Nodup := by
  induction cs generalizing start with
  | nil => exact List.nodup_nil
  | cons a cs ih =>
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      have ht := checkChain_lower cs a.hi finish hc.2 a hm
      omega
    · exact ih a.hi hc.2

theorem paper_cells_nodup : paperCells.Nodup :=
  checkChain_nodup paperCells _ _ paper_chain_checked

theorem passing_count : passingCells.length = 1694 := by decide +kernel

theorem failing_count : failingCells.length = 325 := by decide +kernel

theorem failure_indices_exact : failureIndices = expectedFailureIndices := by decide +kernel

theorem quadratic_passing_count :
    (passingCells.filter quadraticCell).length = 1295 := by decide +kernel

theorem linear_passing_count :
    (passingCells.filter (fun c => !quadraticCell c)).length = 399 := by decide +kernel

theorem all_failures_linear :
    failingCells.all (fun c => !quadraticCell c) = true := by decide +kernel

theorem quadratic_entries_checked :
    (paperStrategies.filter (fun e => quadraticCell e.cell)).all check = true := by
  decide +kernel

theorem equality_count :
    (paperStrategies.filter (fun e => decide
      (e.cell.hi * e.strategy.stepDen =
        3 * e.strategy.yIndex * e.strategy.stepNum * endpointScale))).length = 58 := by
  decide +kernel

/-- First source-order failure: zero-based cell 1497, run083 index 1. -/
def firstFailure : Cell := ⟨35968, 36032, 212657610, 208089486, 1034091, 1⟩

def firstFailureStrategy : SourceStrategy := ⟨1, 8, 12, 125, 669, 2000, 107, 375, 1, false, true, [⟨419, 1000, 470, 156⟩]⟩

theorem firstFailure_at_index : paperCells[1497]? = some firstFailure := by decide +kernel

theorem firstFailure_mem : firstFailure ∈ paperCells := by decide +kernel

theorem firstFailure_strategy : paperStrategy firstFailure = firstFailureStrategy := by
  decide +kernel

/-- Last original cell also fails; its logarithmic deficit is exactly 100. -/
def lastFailure : Cell := ⟨1164800, 1177600, 241696297, 211302341, 1, 1⟩

def lastFailureStrategy : SourceStrategy := ⟨2, 1, 12, 125, 33, 100, 218, 750, 1, false, false, [⟨49, 100, 1114, 371⟩]⟩

theorem lastFailure_at_index : paperCells[2018]? = some lastFailure := by decide +kernel

theorem lastFailure_mem : lastFailure ∈ paperCells := by decide +kernel

theorem lastFailure_strategy : paperStrategy lastFailure = lastFailureStrategy := by
  decide +kernel

end Section4Integration.ClassifiedCutoffs


/-!
Source-faithful real cutoff classification, not an analytic triple-sum estimate.
Exactly 1694 original cells pass and 325 fail; the requested universal is false.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
namespace Section4Integration.ClassifiedCutoffs
open Section4 Section4.Strategy

/-- Integer cross multiplication is equivalent to the requested real inequality. -/
theorem checkValues_iff (c : Cell) (s : SourceStrategy) (hd : 0 < s.stepDen) :
    checkValues c s = true ↔
      (c.hi : ℝ) / endpointScale ≤ 3 * Real.log s.y := by
  have hd' : (0 : ℝ) < s.stepDen := by exact_mod_cast hd
  have hscale : (0 : ℝ) < endpointScale := by norm_num [endpointScale]
  have hy : 3 * ((s.yIndex : ℝ) * ((s.stepNum : ℝ) / s.stepDen)) =
      (3 * (s.yIndex : ℝ) * s.stepNum) / s.stepDen := by ring
  simp only [checkValues, decide_eq_true_eq, SourceStrategy.y, Real.log_exp,
    SourceStrategy.step]
  rw [hy, div_le_div_iff₀ hscale hd']
  norm_cast

theorem lookup_eq_of_mem (es : List Entry) (e : Entry)
    (hn : (es.map Entry.cell).Nodup) (he : e ∈ es) :
    lookup e.cell es = e.strategy := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp he with h | h
    · subst e
      simp [lookup]
    · have hne : a.cell ≠ e.cell := by
        intro heq
        apply hn.1
        rw [heq]
        exact List.mem_map.mpr ⟨e, h, rfl⟩
      simpa only [lookup, ite_eq_right hne] using ih hn.2 h

theorem paperStrategy_of_mem (e : Entry) (he : e ∈ paperStrategies) :
    paperStrategy e.cell = e.strategy := by
  apply lookup_eq_of_mem paperStrategies e
  · simpa only [paperStrategies_match_cells] using paper_cells_nodup
  · exact he

/-- The passing table is an exact filter of the original cell list. -/
theorem passingCells_eq_filter :
    passingCells = paperCells.filter (fun c => checkValues c (paperStrategy c)) := by
  rw [← paperStrategies_match_cells, List.filter_map]
  unfold passingCells passingEntries
  apply congrArg (List.map Entry.cell)
  apply List.filter_congr
  intro e he
  simp only [Function.comp_apply, check, paperStrategy_of_mem e he]

theorem failingCells_eq_filter :
    failingCells = paperCells.filter (fun c => !checkValues c (paperStrategy c)) := by
  rw [← paperStrategies_match_cells, List.filter_map]
  unfold failingCells failingEntries
  apply congrArg (List.map Entry.cell)
  apply List.filter_congr
  intro e he
  simp only [Function.comp_apply, check, paperStrategy_of_mem e he]

theorem passingCells_nodup : passingCells.Nodup := by
  rw [passingCells_eq_filter]
  exact List.Nodup.sublist List.filter_sublist paper_cells_nodup

theorem failingCells_nodup : failingCells.Nodup := by
  rw [failingCells_eq_filter]
  exact List.Nodup.sublist List.filter_sublist paper_cells_nodup

theorem entry_mem_paperCells (e : Entry) (he : e ∈ paperStrategies) :
    e.cell ∈ paperCells := by
  rw [← paperStrategies_match_cells]
  exact List.mem_map.mpr ⟨e, he, rfl⟩

theorem paper_check_iff (c : Cell) (hc : c ∈ paperCells) :
    checkValues c (paperStrategy c) = true ↔
      (c.hi : ℝ) / endpointScale ≤ 3 * Real.log (paperY c) := by
  have h := cutoff_of_entry (paperStrategy_checked c hc)
  simp only [checkCutoff, decide_eq_true_eq] at h
  exact checkValues_iff c (paperStrategy c) h.2.1

/-- Exact passing subset of the ORIGINAL cells and ORIGINAL selected cutoffs. -/
theorem mem_passingCells_iff (c : Cell) :
    c ∈ passingCells ↔ c ∈ paperCells ∧
      (c.hi : ℝ) / endpointScale ≤ 3 * Real.log (paperY c) := by
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨e, he, rfl⟩
    rcases List.mem_filter.mp he with ⟨he, hp⟩
    have hc := entry_mem_paperCells e he
    refine ⟨hc, (paper_check_iff e.cell hc).mp ?_⟩
    simpa only [check, paperStrategy_of_mem e he] using hp
  · rintro ⟨hc, hp⟩
    have hm : c ∈ paperStrategies.map Entry.cell := by
      simpa only [paperStrategies_match_cells] using hc
    rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
    apply List.mem_map.mpr
    refine ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, rfl⟩
    have hx := (paper_check_iff e.cell hc).mpr hp
    simpa only [check, paperStrategy_of_mem e he] using hx

/-- Failure is strict at the original endpoint, not a numerical tolerance. -/
theorem mem_failingCells_iff (c : Cell) :
    c ∈ failingCells ↔ c ∈ paperCells ∧
      3 * Real.log (paperY c) < (c.hi : ℝ) / endpointScale := by
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨e, he, rfl⟩
    rcases List.mem_filter.mp he with ⟨he, hp⟩
    have hc := entry_mem_paperCells e he
    refine ⟨hc, lt_of_not_ge ?_⟩
    intro hh
    have hx := (paper_check_iff e.cell hc).mpr hh
    simp only [paperStrategy_of_mem e he] at hx
    simp only [check, hx, Bool.not_true, Bool.false_eq_true] at hp
  · rintro ⟨hc, hp⟩
    have hm : c ∈ paperStrategies.map Entry.cell := by
      simpa only [paperStrategies_match_cells] using hc
    rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
    apply List.mem_map.mpr
    refine ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, rfl⟩
    have hn : checkValues e.cell (paperStrategy e.cell) ≠ true := by
      intro h
      exact (not_le_of_gt hp) ((paper_check_iff e.cell hc).mp h)
    simpa [check, paperStrategy_of_mem e he] using hn

/-- All 1295 quadratic paper cells satisfy the unchanged cutoff. -/
theorem paper_triple_cutoff_of_quadratic (c : Cell) (hc : c ∈ paperCells)
    (hq : quadraticCell c = true) :
    (c.hi : ℝ) / endpointScale ≤ 3 * Real.log (paperY c) := by
  apply (paper_check_iff c hc).mp
  have hm : c ∈ paperStrategies.map Entry.cell := by
    simpa only [paperStrategies_match_cells] using hc
  rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
  have hf : e ∈ paperStrategies.filter (fun e => quadraticCell e.cell) :=
    List.mem_filter.mpr ⟨he, hq⟩
  have hx := (List.all_eq_true.mp quadratic_entries_checked) e hf
  simpa only [check, paperStrategy_of_mem e he] using hx

theorem firstFailure_gap :
    (firstFailure.hi : ℝ) / endpointScale -
      3 * Real.log (paperY firstFailure) = 1 / 8 := by
  unfold paperY
  rw [firstFailure_strategy]
  norm_num [firstFailure, firstFailureStrategy, endpointScale,
    SourceStrategy.y, SourceStrategy.step]

theorem lastFailure_gap :
    (lastFailure.hi : ℝ) / endpointScale -
      3 * Real.log (paperY lastFailure) = 100 := by
  unfold paperY
  rw [lastFailure_strategy]
  norm_num [lastFailure, lastFailureStrategy, endpointScale,
    SourceStrategy.y, SourceStrategy.step]

/-- The user's all-2019-cell proposition is false for the frozen source data. -/
theorem not_all_paper_triple_cutoffs :
    ¬ (∀ c ∈ paperCells,
      (c.hi : ℝ) / endpointScale ≤ 3 * Real.log (paperY c)) := by
  intro h
  have hbad := h firstFailure firstFailure_mem
  have hgap := firstFailure_gap
  linarith

end Section4Integration.ClassifiedCutoffs


/-!
Actual source-family reduction with the exact frozen cutoff classification.
All 1295 quadratic cells and 399 linear cells use two families. The other 325
linear cells retain all four families. No cell is discarded, and this is not a
numerical principal/character bound or an inhabitant of SourceAnalyticBounds.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Section4Integration.ClassifiedSourceTriples
open scoped BigOperators Classical
open Section4 Section4.Strategy Section4.ConvertedMajorant
open Section4.FiniteRosser Section4.RosserArithmetic
open Section4Integration.TriangularTriple
open Section4Integration Section4Integration.PrimeWindowPlateau
open Section4Integration.ParametricSourceTriples
open Section4Integration.CubicSourceTriples
open Section4Integration.ClassifiedCutoffs
noncomputable section

/-- The cutoff condition is discharged by membership in the certified source list. -/
theorem passing_product_cap (c : Cell) (hc : c ∈ passingCells) (N : ℕ)
    (hcell : InCell c N) : (N:ℝ) ≤ (paperY c)^3 := by
  obtain ⟨hp, hcap⟩ := (mem_passingCells_iff c).mp hc
  exact paper_product_cap c hp N hcell (by simpa only [cellUpper] using hcap)

/-- Each actual all-large family vanishes on the certified passing cells. -/
theorem passing_allLarge_zero (c : Cell) (hc : c ∈ passingCells)
    (N T : ℕ) (hcell : InCell c N) (δ : ℝ) (long : Bool) :
    familyCharge (quadraticCell c) false long N T (cellUpper c) δ
      (paperZ c) (paperY c) = 0 := by
  have hp := ((mem_passingCells_iff c).mp hc).1
  have hz : 0 < paperZ c := lt_of_lt_of_le (by norm_num) (paperZ_ge_one c hp)
  exact familyCharge_false_eq_zero _ _ _ _ _ _ _ _
    (hz.trans (paperZ_lt_paperY c hp)) (passing_product_cap c hc N hcell)

/-- Preserve all four source families in every failing cell. -/
def paperClassifiedFamilyCharge (c : Cell) (N T : ℕ) (δ : ℝ) : ℝ :=
  if c ∈ passingCells then
    twoFamilyCharge (quadraticCell c) N T (cellUpper c) δ (paperZ c) (paperY c)
  else paperFourFamilyCharge c N T δ

theorem classified_eq_two_of_passing (c : Cell) (hc : c ∈ passingCells)
    (N T : ℕ) (δ : ℝ) :
    paperClassifiedFamilyCharge c N T δ =
      twoFamilyCharge (quadraticCell c) N T (cellUpper c) δ (paperZ c) (paperY c) := by
  simp only [paperClassifiedFamilyCharge, if_pos hc]

theorem classified_eq_four_of_failing (c : Cell) (hc : c ∈ failingCells)
    (N T : ℕ) (δ : ℝ) :
    paperClassifiedFamilyCharge c N T δ = paperFourFamilyCharge c N T δ := by
  have hf := ((mem_failingCells_iff c).mp hc).2
  have hn : c ∉ passingCells := by
    intro hm
    exact (not_le_of_gt hf) (((mem_passingCells_iff c).mp hm).2)
  simp only [paperClassifiedFamilyCharge, if_neg hn]

/-- This equality, rather than a changed mathematical object, justifies the choice. -/
theorem classified_eq_four (c : Cell) (hc : c ∈ paperCells)
    (N T : ℕ) (δ : ℝ) (hcell : InCell c N) :
    paperClassifiedFamilyCharge c N T δ = paperFourFamilyCharge c N T δ := by
  unfold paperClassifiedFamilyCharge
  split_ifs with hp
  · unfold paperFourFamilyCharge
    have hz : 0 < paperZ c := lt_of_lt_of_le (by norm_num) (paperZ_ge_one c hc)
    exact (fourFamilyCharge_eq_two _ _ _ _ _ _ _
      (hz.trans (paperZ_lt_paperY c hc)) (passing_product_cap c hp N hcell)).symm
  · rfl

/-- Uniform actual-source reduction across all original 2019 cells. -/
theorem paper_source_classified_reduction (c : Cell) (hc : c ∈ paperCells)
    (N T : ℕ) (hcell : InCell c N) {δ : ℝ} (hδ : 0 < δ) :
    positiveTripleSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) ≤
      (Real.log (N:ℝ)*(T:ℝ) + paperClassifiedFamilyCharge c N T δ) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  rw [classified_eq_four c hc N T δ hcell]
  exact paper_source_triple_reduction c hc N T hcell hδ

/-- In particular the whole quadratic branch has two families, with no free cap. -/
theorem paper_source_two_of_quadratic (c : Cell) (hc : c ∈ paperCells)
    (hq : quadraticCell c = true) (N T : ℕ) (hcell : InCell c N)
    {δ : ℝ} (hδ : 0 < δ) :
    positiveTripleSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) ≤
      (Real.log (N:ℝ)*(T:ℝ) +
        twoFamilyCharge (quadraticCell c) N T (cellUpper c) δ (paperZ c) (paperY c)) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  apply paper_source_triple_reduction_of_cubic_cap c hc N T hcell hδ
  simpa only [cellUpper] using paper_triple_cutoff_of_quadratic c hc hq

end
end Section4Integration.ClassifiedSourceTriples
