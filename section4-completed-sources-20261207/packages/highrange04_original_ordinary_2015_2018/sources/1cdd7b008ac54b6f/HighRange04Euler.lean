import Section4Integration.HighRange04GapCore
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
namespace Section4Integration.HighRange04
open Section4 Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearFiniteInputs Section4Integration.LinearFiniteFast
open Section4Integration.LinearPsiSieveBins
open Section4Integration.LinearFiniteChunks
noncomputable section
namespace Euler
theorem bound416 : (1721109671799105607448:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 416) := by
  rw [gap_source 416 (by decide)]
  exact Section4Integration.LinearProductionEuler.euler_full416_lower
theorem bound417 : (1716982310454800945999:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 417) :=
  euler_forward 416 (by decide) 1721109671799105607448 1716982310454800945999
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) bound416
theorem bound418 : (1712874697252334269663:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 418) :=
  euler_forward 417 (by decide) 1716982310454800945999 1712874697252334269663
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) bound417
theorem bound419 : (1708786690794198526570:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 419) :=
  euler_forward 418 (by decide) 1712874697252334269663 1708786690794198526570
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) bound418
theorem bound420 : (1704718151033625528517:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 420) :=
  euler_forward 419 (by decide) 1708786690794198526570 1704718151033625528517
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) bound419
theorem bound421 : (1700668939253188390378:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 421) :=
  euler_forward 420 (by decide) 1704718151033625528517 1700668939253188390378
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) bound420
theorem bound422 : (1696638918050473579624:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 422) :=
  euler_forward 421 (by decide) 1700668939253188390378 1696638918050473579624
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) bound421
theorem bound423 : (1692627951322222690550:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 423) :=
  euler_forward 422 (by decide) 1696638918050473579624 1692627951322222690550
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) bound422
theorem bound424 : (1688635904248662413643:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 424) :=
  euler_forward 423 (by decide) 1692627951322222690550 1688635904248662413643
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) bound423
theorem bound425 : (1684662643278020111656:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 425) :=
  euler_forward 424 (by decide) 1688635904248662413643 1684662643278020111656
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) bound424
theorem bound426 : (1680708036116276442089:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 426) :=
  euler_forward 425 (by decide) 1684662643278020111656 1680708036116276442089
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) bound425
theorem bound427 : (1676771951703581710022:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 427) :=
  euler_forward 426 (by decide) 1680708036116276442089 1676771951703581710022
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) bound426
theorem bound428 : (1672854260209413661355:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 428) :=
  euler_forward 427 (by decide) 1676771951703581710022 1672854260209413661355
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) bound427
theorem bound429 : (1668954833011040840699:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 429) :=
  euler_forward 428 (by decide) 1672854260209413661355 1668954833011040840699
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) bound428
theorem bound430 : (1665073542683936529127:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 430) :=
  euler_forward 429 (by decide) 1668954833011040840699 1665073542683936529127
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) bound429
theorem bound431 : (1661210262985633435673:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 431) :=
  euler_forward 430 (by decide) 1665073542683936529127 1661210262985633435673
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) bound430
theorem bound432 : (1657364868841432142634:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 432) :=
  euler_forward 431 (by decide) 1661210262985633435673 1657364868841432142634
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) bound431
theorem bound433 : (1653537236333591087150:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 433) :=
  euler_forward 432 (by decide) 1657364868841432142634 1653537236333591087150
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) bound432
theorem bound434 : (1649727242684021027752:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 434) :=
  euler_forward 433 (by decide) 1653537236333591087150 1649727242684021027752
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) bound433
theorem bound435 : (1645934766247086429042:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 435) :=
  euler_forward 434 (by decide) 1649727242684021027752 1645934766247086429042
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) bound434
theorem bound436 : (1642159686490954447174:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (stagePrimes (binData 436) 436) :=
  euler_forward 435 (by decide) 1645934766247086429042 1642159686490954447174
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) bound435
theorem full_bound422 : (1696638918050473579624:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (completeOddPrimes 1 422) := by
  simpa only [gap_source 422 (by decide)] using bound422
theorem inverse422 : (eulerVolume primeDensity (completeOddPrimes 1 422))⁻¹ ≤
    (1000000000000000000000000:ℝ)/1696638918050473579624 := by
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1696638918050473579624/1000000000000000000000000) full_bound422
  simpa only [one_div, inv_div] using h
theorem full_bound426 : (1680708036116276442089:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (completeOddPrimes 1 426) := by
  simpa only [gap_source 426 (by decide)] using bound426
theorem inverse426 : (eulerVolume primeDensity (completeOddPrimes 1 426))⁻¹ ≤
    (1000000000000000000000000:ℝ)/1680708036116276442089 := by
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1680708036116276442089/1000000000000000000000000) full_bound426
  simpa only [one_div, inv_div] using h
theorem full_bound432 : (1657364868841432142634:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (completeOddPrimes 1 432) := by
  simpa only [gap_source 432 (by decide)] using bound432
theorem inverse432 : (eulerVolume primeDensity (completeOddPrimes 1 432))⁻¹ ≤
    (1000000000000000000000000:ℝ)/1657364868841432142634 := by
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1657364868841432142634/1000000000000000000000000) full_bound432
  simpa only [one_div, inv_div] using h
theorem full_bound436 : (1642159686490954447174:ℝ)/1000000000000000000000000 ≤
    eulerVolume primeDensity (completeOddPrimes 1 436) := by
  simpa only [gap_source 436 (by decide)] using bound436
theorem inverse436 : (eulerVolume primeDensity (completeOddPrimes 1 436))⁻¹ ≤
    (1000000000000000000000000:ℝ)/1642159686490954447174 := by
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1642159686490954447174/1000000000000000000000000) full_bound436
  simpa only [one_div, inv_div] using h
end Euler
end
end Section4Integration.HighRange04
