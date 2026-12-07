import TripleRun1QMassInterval435
import TripleRun1UniformColumn435
namespace TripleRun1QMassGroup0435
open Real TripleRun1QMassInterval435 TripleRun1CoupledCap435
open TripleRun1UniformColumn435 TripleRun1UniformExpr435 TripleScalarGrid435
open Section4.IntervalArithmetic Section4Integration.PrimeMomentRounding
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem endpoint000 :
    (61:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 0) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 0) < (61:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨61000000000000000000000000,61999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 0:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 0))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint001 :
    (63:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 1) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 1) < (63:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨63000000000000000000000000,63999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 1:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 1))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint002 :
    (64:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 2) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 2) < (64:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨64000000000000000000000000,64999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 2:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 2))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint003 :
    (66:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 3) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 3) < (66:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨66000000000000000000000000,66999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 3:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 3))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint004 :
    (67:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 4) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 4) < (67:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨67000000000000000000000000,67999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 4:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 4))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint005 :
    (69:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 5) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 5) < (69:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨69000000000000000000000000,69999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 5:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 5))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint006 :
    (71:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 6) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 6) < (71:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨71000000000000000000000000,71999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 6:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 6))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint007 :
    (72:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 7) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 7) < (72:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨72000000000000000000000000,72999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 7:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 7))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint008 :
    (74:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 8) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 8) < (74:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨74000000000000000000000000,74999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 8:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 8))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint009 :
    (76:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 9) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 9) < (76:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨76000000000000000000000000,76999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 9:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 9))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint010 :
    (77:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 10) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 10) < (77:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨77000000000000000000000000,77999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 10:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 10))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint011 :
    (79:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 11) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 11) < (79:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨79000000000000000000000000,79999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 11:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 11))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint012 :
    (81:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 12) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 12) < (81:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨81000000000000000000000000,81999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 12:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 12))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint013 :
    (83:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 13) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 13) < (83:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨83000000000000000000000000,83999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 13:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 13))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint014 :
    (85:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 14) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 14) < (85:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨85000000000000000000000000,85999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 14:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 14))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint015 :
    (87:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 15) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 15) < (87:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨87000000000000000000000000,87999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 15:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 15))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint016 :
    (89:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 16) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 16) < (89:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨89000000000000000000000000,89999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 16:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 16))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint017 :
    (91:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 17) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 17) < (91:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨91000000000000000000000000,91999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 17:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 17))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint018 :
    (93:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 18) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 18) < (93:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨93000000000000000000000000,93999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 18:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 18))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint019 :
    (95:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 19) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 19) < (95:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨95000000000000000000000000,95999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 19:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 19))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint020 :
    (98:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 20) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 20) < (98:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨98000000000000000000000000,98999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 20:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 20))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint021 :
    (100:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 21) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 21) < (100:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨100000000000000000000000000,100999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 21:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 21))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint022 :
    (102:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 22) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 22) < (102:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨102000000000000000000000000,102999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 22:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 22))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint023 :
    (105:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 23) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 23) < (105:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨105000000000000000000000000,105999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 23:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 23))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint024 :
    (107:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 24) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 24) < (107:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨107000000000000000000000000,107999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 24:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 24))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint025 :
    (109:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 25) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 25) < (109:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨109000000000000000000000000,109999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 25:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 25))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint026 :
    (112:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 26) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 26) < (112:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨112000000000000000000000000,112999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 26:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 26))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint027 :
    (115:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 27) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 27) < (115:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨115000000000000000000000000,115999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 27:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 27))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint028 :
    (117:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 28) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 28) < (117:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨117000000000000000000000000,117999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 28:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 28))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint029 :
    (120:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 29) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 29) < (120:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨120000000000000000000000000,120999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 29:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 29))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint030 :
    (123:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 30) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 30) < (123:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨123000000000000000000000000,123999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 30:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 30))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint031 :
    (126:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 31) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 31) < (126:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨126000000000000000000000000,126999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 31:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 31))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint032 :
    (129:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 32) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 32) < (129:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨129000000000000000000000000,129999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 32:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 32))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint033 :
    (132:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 33) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 33) < (132:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨132000000000000000000000000,132999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 33:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 33))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint034 :
    (135:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 34) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 34) < (135:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨135000000000000000000000000,135999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 34:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 34))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint035 :
    (138:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 35) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 35) < (138:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨138000000000000000000000000,138999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 35:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 35))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint036 :
    (141:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 36) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 36) < (141:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨141000000000000000000000000,141999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 36:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 36))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint037 :
    (144:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 37) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 37) < (144:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨144000000000000000000000000,144999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 37:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 37))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint038 :
    (148:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 38) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 38) < (148:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨148000000000000000000000000,148999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 38:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 38))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint039 :
    (151:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 39) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 39) < (151:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨151000000000000000000000000,151999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 39:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 39))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint040 :
    (155:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 40) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 40) < (155:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨155000000000000000000000000,155999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 40:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 40))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint041 :
    (158:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 41) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 41) < (158:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨158000000000000000000000000,158999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 41:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 41))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint042 :
    (162:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 42) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 42) < (162:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨162000000000000000000000000,162999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 42:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 42))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint043 :
    (166:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 43) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 43) < (166:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨166000000000000000000000000,166999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 43:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 43))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint044 :
    (170:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 44) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 44) < (170:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨170000000000000000000000000,170999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 44:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 44))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint045 :
    (174:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 45) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 45) < (174:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨174000000000000000000000000,174999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 45:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 45))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint046 :
    (178:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 46) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 46) < (178:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨178000000000000000000000000,178999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 46:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 46))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint047 :
    (182:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 47) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 47) < (182:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨182000000000000000000000000,182999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 47:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 47))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint048 :
    (186:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 48) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 48) < (186:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨186000000000000000000000000,186999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 48:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 48))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint049 :
    (191:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 49) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 49) < (191:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨191000000000000000000000000,191999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 49:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 49))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint050 :
    (195:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 50) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 50) < (195:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨195000000000000000000000000,195999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 50:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 50))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint051 :
    (200:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 51) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 51) < (200:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨200000000000000000000000000,200999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 51:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 51))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint052 :
    (204:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 52) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 52) < (204:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨204000000000000000000000000,204999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 52:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 52))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint053 :
    (209:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 53) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 53) < (209:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨209000000000000000000000000,209999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 53:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 53))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint054 :
    (214:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 54) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 54) < (214:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨214000000000000000000000000,214999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 54:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 54))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint055 :
    (219:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 55) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 55) < (219:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨219000000000000000000000000,219999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 55:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 55))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint056 :
    (224:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 56) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 56) < (224:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨224000000000000000000000000,224999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 56:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 56))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint057 :
    (229:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 57) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 57) < (229:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨229000000000000000000000000,229999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 57:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 57))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint058 :
    (235:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 58) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 58) < (235:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨235000000000000000000000000,235999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 58:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 58))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint059 :
    (240:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 59) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 59) < (240:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨240000000000000000000000000,240999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 59:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 59))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint060 :
    (246:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 60) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 60) < (246:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨246000000000000000000000000,246999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 60:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 60))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint061 :
    (251:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 61) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 61) < (251:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨251000000000000000000000000,251999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 61:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 61))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint062 :
    (257:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 62) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 62) < (257:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨257000000000000000000000000,257999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 62:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 62))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint063 :
    (263:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 63) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 63) < (263:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨263000000000000000000000000,263999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 63:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 63))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint064 :
    (269:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 64) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 64) < (269:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨269000000000000000000000000,269999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 64:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 64))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint065 :
    (276:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 65) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 65) < (276:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨276000000000000000000000000,276999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 65:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 65))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint066 :
    (282:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 66) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 66) < (282:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨282000000000000000000000000,282999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 66:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 66))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint067 :
    (289:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 67) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 67) < (289:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨289000000000000000000000000,289999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 67:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 67))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint068 :
    (295:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 68) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 68) < (295:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨295000000000000000000000000,295999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 68:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 68))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint069 :
    (302:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 69) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 69) < (302:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨302000000000000000000000000,302999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 69:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 69))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint070 :
    (309:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 70) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 70) < (309:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨309000000000000000000000000,309999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 70:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 70))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint071 :
    (317:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 71) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 71) < (317:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨317000000000000000000000000,317999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 71:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 71))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint072 :
    (324:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 72) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 72) < (324:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨324000000000000000000000000,324999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 72:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 72))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint073 :
    (332:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 73) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 73) < (332:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨332000000000000000000000000,332999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 73:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 73))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint074 :
    (339:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 74) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 74) < (339:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨339000000000000000000000000,339999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 74:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 74))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint075 :
    (347:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 75) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 75) < (347:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨347000000000000000000000000,347999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 75:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 75))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint076 :
    (355:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 76) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 76) < (355:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨355000000000000000000000000,355999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 76:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 76))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint077 :
    (364:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 77) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 77) < (364:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨364000000000000000000000000,364999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 77:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 77))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint078 :
    (372:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 78) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 78) < (372:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨372000000000000000000000000,372999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 78:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 78))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint079 :
    (381:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 79) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 79) < (381:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨381000000000000000000000000,381999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 79:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 79))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint080 :
    (390:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 80) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 80) < (390:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨390000000000000000000000000,390999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 80:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 80))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint081 :
    (399:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 81) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 81) < (399:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨399000000000000000000000000,399999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 81:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 81))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint082 :
    (408:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 82) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 82) < (408:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨408000000000000000000000000,408999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 82:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 82))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint083 :
    (418:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 83) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 83) < (418:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨418000000000000000000000000,418999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 83:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 83))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint084 :
    (427:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 84) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 84) < (427:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨427000000000000000000000000,427999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 84:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 84))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint085 :
    (437:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 85) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 85) < (437:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨437000000000000000000000000,437999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 85:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 85))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint086 :
    (447:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 86) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 86) < (447:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨447000000000000000000000000,447999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 86:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 86))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint087 :
    (458:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 87) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 87) < (458:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨458000000000000000000000000,458999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 87:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 87))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint088 :
    (469:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 88) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 88) < (469:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨469000000000000000000000000,469999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 88:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 88))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint089 :
    (479:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 89) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 89) < (479:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨479000000000000000000000000,479999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 89:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 89))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint090 :
    (491:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 90) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 90) < (491:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨491000000000000000000000000,491999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 90:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 90))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint091 :
    (502:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 91) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 91) < (502:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨502000000000000000000000000,502999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 91:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 91))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint092 :
    (514:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 92) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 92) < (514:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨514000000000000000000000000,514999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 92:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 92))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint093 :
    (526:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 93) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 93) < (526:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨526000000000000000000000000,526999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 93:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 93))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint094 :
    (538:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 94) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 94) < (538:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨538000000000000000000000000,538999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 94:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 94))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint095 :
    (551:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 95) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 95) < (551:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨551000000000000000000000000,551999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 95:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 95))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint096 :
    (563:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 96) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 96) < (563:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨563000000000000000000000000,563999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 96:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 96))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint097 :
    (576:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 97) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 97) < (576:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨576000000000000000000000000,576999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 97:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 97))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint098 :
    (590:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 98) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 98) < (590:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨590000000000000000000000000,590999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 98:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 98))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint099 :
    (604:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 99) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 99) < (604:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨604000000000000000000000000,604999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 99:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 99))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint100 :
    (618:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 100) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 100) < (618:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨618000000000000000000000000,618999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 100:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 100))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint101 :
    (632:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 101) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 101) < (632:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨632000000000000000000000000,632999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 101:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 101))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint102 :
    (647:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 102) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 102) < (647:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨647000000000000000000000000,647999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 102:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 102))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint103 :
    (662:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 103) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 103) < (662:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨662000000000000000000000000,662999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 103:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 103))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint104 :
    (677:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 104) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 104) < (677:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨677000000000000000000000000,677999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 104:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 104))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint105 :
    (693:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 105) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 105) < (693:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨693000000000000000000000000,693999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 105:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 105))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint106 :
    (709:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 106) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 106) < (709:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨709000000000000000000000000,709999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 106:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 106))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint107 :
    (726:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 107) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 107) < (726:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨726000000000000000000000000,726999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 107:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 107))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint108 :
    (743:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 108) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 108) < (743:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨743000000000000000000000000,743999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 108:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 108))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint109 :
    (760:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 109) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 109) < (760:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨760000000000000000000000000,760999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 109:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 109))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint110 :
    (778:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 110) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 110) < (778:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨778000000000000000000000000,778999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 110:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 110))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint111 :
    (796:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 111) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 111) < (796:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨796000000000000000000000000,796999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 111:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 111))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

private theorem endpoint112 :
    (814:ℝ) ≤ exp (TripleRun1QBins435.qEdge 1 0 112 112) ∧
    exp (TripleRun1QBins435.qEdge 1 0 112 112) < (814:ℝ)+1 := by
  rw [← qEdgeQ_cast]
  have he : GridEncloses precision ⟨814000000000000000000000000,814999999999999999999999999⟩
      (exp ((qEdgeQ 1 0 112 112:ℚ):ℝ)) :=
    covers_sound (by decide +kernel) (rationalExpGrid_sound (qEdgeQ 1 0 112 112))
  norm_num [GridEncloses, GridInterval.real, precision] at he
  constructor
  · exact he.1
  · linarith [he.2]

def massTable (d : Bool) : ℕ → ℚ
 | 1 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 2 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 3 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 4 => if d then (0/1:ℚ) else (1401631865142771712/88986378248019927675:ℚ)
 | 5 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 6 => if d then (1401631865142771712/94298997844916639775:ℚ) else (15297219423560794112/1037288976294083037525:ℚ)
 | 7 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 8 => if d then (1401631865142771712/96955307643364995825:ℚ) else (15297219423560794112/1066508384077014954075:ℚ)
 | 9 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 10 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 11 => if d then (1401631865142771712/104924237038710063975:ℚ) else (15297219423560794112/1154166607425810703725:ℚ)
 | 12 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 13 => if d then (1401631865142771712/110236856635606776075:ℚ) else (15297219423560794112/1212605422991674536825:ℚ)
 | 14 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 15 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 16 => if d then (1401631865142771712/118205786030951844225:ℚ) else (15297219423560794112/1300263646340470286475:ℚ)
 | 17 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 18 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 19 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 20 => if d then (1401631865142771712/128831025224745268425:ℚ) else (15297219423560794112/1417141277472197952675:ℚ)
 | 21 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 22 => if d then (1401631865142771712/134143644821641980525:ℚ) else (15297219423560794112/1475580093038061785775:ℚ)
 | 23 => if d then (1401631865142771712/136799954620090336575:ℚ) else (15297219423560794112/1504799500820993702325:ℚ)
 | 24 => if d then (1401631865142771712/142112574216987048675:ℚ) else (15297219423560794112/1563238316386857535425:ℚ)
 | 25 => if d then (1401631865142771712/144768884015435404725:ℚ) else (15297219423560794112/1592457724169789451975:ℚ)
 | 26 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 27 => if d then (1401631865142771712/150081503612332116825:ℚ) else (15297219423560794112/1650896539735653285075:ℚ)
 | 28 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 29 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 30 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 31 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 32 => if d then (1401631865142771712/168675672201470609175:ℚ) else (15297219423560794112/1855432394216176700925:ℚ)
 | 33 => if d then (1401631865142771712/173988291798367321275:ℚ) else (15297219423560794112/1913871209782040534025:ℚ)
 | 34 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 35 => if d then (1401631865142771712/181957221193712389425:ℚ) else (15297219423560794112/2001529433130836283675:ℚ)
 | 36 => if d then (1401631865142771712/184613530992160745475:ℚ) else (15297219423560794112/2030748840913768200225:ℚ)
 | 37 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 38 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 39 => if d then (5606527460571086848/398428761035263751793:ℚ) else (61188877694243176448/4382716371387901269723:ℚ)
 | 40 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 41 => if d then (1401631865142771712/208520319178195949925:ℚ) else (15297219423560794112/2293723510960155449175:ℚ)
 | 42 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 43 => if d then (1401631865142771712/216489248573541018075:ℚ) else (15297219423560794112/2381381734308951198825:ℚ)
 | 44 => if d then (1401631865142771712/221801868170437730175:ℚ) else (15297219423560794112/2439820549874815031925:ℚ)
 | 45 => if d then (1401631865142771712/229770797565782798325:ℚ) else (15297219423560794112/2527478773223610781575:ℚ)
 | 46 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 47 => if d then (11213054921142173696/956242012888092085155:ℚ) else (122377755388486352896/10518662141769012936705:ℚ)
 | 48 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 49 => if d then (1401631865142771712/253677585751818002775:ℚ) else (15297219423560794112/2790453443269998030525:ℚ)
 | 50 => if d then (1401631865142771712/256333895550266358825:ℚ) else (15297219423560794112/2819672851052929947075:ℚ)
 | 51 => if d then (5606527460571086848/525935924386721728425:ℚ) else (61188877694243176448/5785295168253939012675:ℚ)
 | 52 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 53 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 54 => if d then (1401631865142771712/280240683736301563275:ℚ) else (15297219423560794112/3082647521099317196025:ℚ)
 | 55 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 56 => if d then (1401631865142771712/296178542526991699575:ℚ) else (15297219423560794112/3257963967796908695325:ℚ)
 | 57 => if d then (11213054921142173696/1211253967129306074975:ℚ) else (122377755388486352896/13323793638422366824725:ℚ)
 | 58 => if d then (1401631865142771712/309460091519233479825:ℚ) else (15297219423560794112/3404061006711568278075:ℚ)
 | 59 => if d then (1401631865142771712/317429020914578547975:ℚ) else (15297219423560794112/3491719230060364027725:ℚ)
 | 60 => if d then (1401631865142771712/320085330713026904025:ℚ) else (15297219423560794112/3520938637843295944275:ℚ)
 | 61 => if d then (1401631865142771712/333366879705268684275:ℚ) else (15297219423560794112/3667035676757955527025:ℚ)
 | 62 => if d then (1401631865142771712/341335809100613752425:ℚ) else (15297219423560794112/3754693900106751276675:ℚ)
 | 63 => if d then (1401631865142771712/349304738495958820575:ℚ) else (15297219423560794112/3842352123455547026325:ℚ)
 | 64 => if d then (1401631865142771712/357273667891303888725:ℚ) else (15297219423560794112/3930010346804342775975:ℚ)
 | 65 => if d then (1401631865142771712/359929977689752244775:ℚ) else (15297219423560794112/3959229754587274692525:ℚ)
 | 66 => if d then (86901175638851846144/11486621432323593881325:ℚ) else (948427604260769234944/126352835755559532694575:ℚ)
 | 67 => if d then (1401631865142771712/375867836480442381075:ℚ) else (15297219423560794112/4134546201284866191825:ℚ)
 | 68 => if d then (1401631865142771712/389149385472684161325:ℚ) else (15297219423560794112/4280643240199525774575:ℚ)
 | 69 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 70 => if d then (1401631865142771712/407743554061822653675:ℚ) else (15297219423560794112/4485179094680049190425:ℚ)
 | 71 => if d then (413693046628754213568512/40983846606591794191561275:ℚ) else (4514989610083391942950912/450822312672509736107174025:ℚ)
 | 72 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 73 => if d then (1401631865142771712/439619271643202926275:ℚ) else (15297219423560794112/4835811988075232189025:ℚ)
 | 74 => if d then (1401631865142771712/447588201038547994425:ℚ) else (15297219423560794112/4923470211424027938675:ℚ)
 | 75 => if d then (1401631865142771712/460869750030789774675:ℚ) else (15297219423560794112/5069567250338687521425:ℚ)
 | 76 => if d then (2803263730285543424/466167233959319259675:ℚ) else (30594438847121588224/5127839573552511856425:ℚ)
 | 77 => if d then (1401631865142771712/476807608821479910975:ℚ) else (15297219423560794112/5244883697036279020725:ℚ)
 | 78 => if d then (1401631865142771712/487432848015273335175:ℚ) else (15297219423560794112/5361761328168006686925:ℚ)
 | 79 => if d then (1054027162587364327424/187757273638624374860175:ℚ) else (11503509006517717172224/2065330010024868123461925:ℚ)
 | 80 => if d then (1082059799890219761664/197877813970712611410675:ℚ) else (11809453394988933054464/2176655953677838725517425:ℚ)
 | 81 => if d then (1401631865142771712/527277494991998675925:ℚ) else (15297219423560794112/5800052444911985435175:ℚ)
 | 82 => if d then (1401631865142771712/532590114588895388025:ℚ) else (15297219423560794112/5858491260477849268275:ℚ)
 | 83 => if d then (1401631865142771712/543215353782688812225:ℚ) else (15297219423560794112/5975368891609576934475:ℚ)
 | 84 => if d then (11213054921142173696/2231287581602340756495:ℚ) else (122377755388486352896/24544163397625748321445:ℚ)
 | 85 => if d then (44852219684568694784/9180157472515325020725:ℚ) else (489511021553945411584/100981732197668575227975:ℚ)
 | 86 => if d then (2803263730285543424/585704263801406960925:ℚ) else (30594438847121588224/6442746901815476570175:ℚ)
 | 87 => if d then (423292823273117057024/90842696078835587161275:ℚ) else (4619760265915359821824/999269656867191458774025:ℚ)
 | 88 => if d then (903983873055695758426112/132387665994434609498765025:ℚ) else (9865956964444957723328512/1456264325938780704486415275:ℚ)
 | 89 => if d then (1401631865142771712/636186196728381273975:ℚ) else (15297219423560794112/6998048164012194013725:ℚ)
 | 90 => if d then (456931988036543578112/105861471679262592267975:ℚ) else (4986893532080818880512/1164476188471888514947725:ℚ)
 | 91 => if d then (1401631865142771712/662749294712864834475:ℚ) else (15297219423560794112/7290242241841513179225:ℚ)
 | 92 => if d then (128950131593134997504/30913046762151693382425:ℚ) else (1407344186967593058304/340043514383668627206675:ℚ)
 | 93 => if d then (5606527460571086848/1386588626073952876575:ℚ) else (61188877694243176448/15252474886813481642325:ℚ)
 | 94 => if d then (0/1:ℚ) else (0/1:ℚ)
 | 95 => if d then (89704439369137389568/23119817344865490023775:ℚ) else (979022043107890823168/254317990793520390261525:ℚ)
 | 96 => if d then (44852219684568694784/11899926371503120315365:ℚ) else (489511021553945411584/130899190086534323469015:ℚ)
 | 97 => if d then (5606527460571086848/1514091924922934091735:ℚ) else (61188877694243176448/16655011174152275009085:ℚ)
 | 98 => if d then (543833163675395424256/149948245404109957629825:ℚ) else (5935321136341588115456/1649430699445209533928075:ℚ)
 | 99 => if d then (1501987305055129023807488/283533720290522284839431175:ℚ) else (16392485037068323409625088/3118870923195745133233742925:ℚ)
 | 100 => if d then (1576598972500409047580672/304917997002656976933669675:ℚ) else (17206786621423311601795072/3354097967029226746270366425:ℚ)
 | 101 => if d then (70081593257138585600/20750507757322898824269:ℚ) else (764860971178039705600/228255585330551887066959:ℚ)
 | 102 => if d then (60072540108154052804608/12213046589676581796372225:ℚ) else (655623527274392074846208/134343512486442399760094475:ℚ)
 | 103 => if d then (106982355370752336461824/22222855511970042850195275:ℚ) else (1167590866942124732186624/244451410631670471352148025:ℚ)
 | 104 => if d then (2803263730285543424/896496686428769208783:ℚ) else (30594438847121588224/9861463550716461296613:ℚ)
 | 105 => if d then (641947394235389444096/208942229717849497144275:ℚ) else (7006126495990843703296/2298364526896344468587025:ℚ)
 | 106 => if d then (131753395323420540928/44006995887233966401815:ℚ) else (1437938625814714646528/484076954759573630419965:ℚ)
 | 107 => if d then (1401631865142771712/954943372542183999975:ℚ) else (15297219423560794112/10504377097964023999725:ℚ)
 | 108 => if d then (2230552579900051387314601984/388615721686971817406028836175:ℚ) else (24343947293924485087280758784/4274772938556689991466317197925:ℚ)
 | 109 => if d then (5606527460571086848/2002825881414429115275:ℚ) else (61188877694243176448/22031084695558720268025:ℚ)
 | 110 => if d then (353991938964862995267584/85830408417817626332044275:ℚ) else (3863419845956243478544384/944134492595993889652487025:ℚ)
 | 111 => if d then (1401631865142771712/1045257905689428105675:ℚ) else (15297219423560794112/11497836962583709162425:ℚ)
 | 112 => if d then (389901747349820806529024/99215239668169847212215225:ℚ) else (4255334607587871023693824/1091367636349868319334367475:ℚ)
 | _ => 0

private theorem bin001 (d : Bool) :
    caseQMass d 0 112 1 ≤ (massTable d 1:ℝ) := by
  apply caseQMass_le_checked d 0 112 1 61 63 (massTable d 1)
    endpoint000.1 endpoint001.2
  cases d <;> decide +kernel

private theorem bin002 (d : Bool) :
    caseQMass d 0 112 2 ≤ (massTable d 2:ℝ) := by
  apply caseQMass_le_checked d 0 112 2 63 64 (massTable d 2)
    endpoint001.1 endpoint002.2
  cases d <;> decide +kernel

private theorem bin003 (d : Bool) :
    caseQMass d 0 112 3 ≤ (massTable d 3:ℝ) := by
  apply caseQMass_le_checked d 0 112 3 64 66 (massTable d 3)
    endpoint002.1 endpoint003.2
  cases d <;> decide +kernel

private theorem bin004 (d : Bool) :
    caseQMass d 0 112 4 ≤ (massTable d 4:ℝ) := by
  apply caseQMass_le_checked d 0 112 4 66 67 (massTable d 4)
    endpoint003.1 endpoint004.2
  cases d <;> decide +kernel

private theorem bin005 (d : Bool) :
    caseQMass d 0 112 5 ≤ (massTable d 5:ℝ) := by
  apply caseQMass_le_checked d 0 112 5 67 69 (massTable d 5)
    endpoint004.1 endpoint005.2
  cases d <;> decide +kernel

private theorem bin006 (d : Bool) :
    caseQMass d 0 112 6 ≤ (massTable d 6:ℝ) := by
  apply caseQMass_le_checked d 0 112 6 69 71 (massTable d 6)
    endpoint005.1 endpoint006.2
  cases d <;> decide +kernel

private theorem bin007 (d : Bool) :
    caseQMass d 0 112 7 ≤ (massTable d 7:ℝ) := by
  apply caseQMass_le_checked d 0 112 7 71 72 (massTable d 7)
    endpoint006.1 endpoint007.2
  cases d <;> decide +kernel

private theorem bin008 (d : Bool) :
    caseQMass d 0 112 8 ≤ (massTable d 8:ℝ) := by
  apply caseQMass_le_checked d 0 112 8 72 74 (massTable d 8)
    endpoint007.1 endpoint008.2
  cases d <;> decide +kernel

private theorem bin009 (d : Bool) :
    caseQMass d 0 112 9 ≤ (massTable d 9:ℝ) := by
  apply caseQMass_le_checked d 0 112 9 74 76 (massTable d 9)
    endpoint008.1 endpoint009.2
  cases d <;> decide +kernel

private theorem bin010 (d : Bool) :
    caseQMass d 0 112 10 ≤ (massTable d 10:ℝ) := by
  apply caseQMass_le_checked d 0 112 10 76 77 (massTable d 10)
    endpoint009.1 endpoint010.2
  cases d <;> decide +kernel

private theorem bin011 (d : Bool) :
    caseQMass d 0 112 11 ≤ (massTable d 11:ℝ) := by
  apply caseQMass_le_checked d 0 112 11 77 79 (massTable d 11)
    endpoint010.1 endpoint011.2
  cases d <;> decide +kernel

private theorem bin012 (d : Bool) :
    caseQMass d 0 112 12 ≤ (massTable d 12:ℝ) := by
  apply caseQMass_le_checked d 0 112 12 79 81 (massTable d 12)
    endpoint011.1 endpoint012.2
  cases d <;> decide +kernel

private theorem bin013 (d : Bool) :
    caseQMass d 0 112 13 ≤ (massTable d 13:ℝ) := by
  apply caseQMass_le_checked d 0 112 13 81 83 (massTable d 13)
    endpoint012.1 endpoint013.2
  cases d <;> decide +kernel

private theorem bin014 (d : Bool) :
    caseQMass d 0 112 14 ≤ (massTable d 14:ℝ) := by
  apply caseQMass_le_checked d 0 112 14 83 85 (massTable d 14)
    endpoint013.1 endpoint014.2
  cases d <;> decide +kernel

private theorem bin015 (d : Bool) :
    caseQMass d 0 112 15 ≤ (massTable d 15:ℝ) := by
  apply caseQMass_le_checked d 0 112 15 85 87 (massTable d 15)
    endpoint014.1 endpoint015.2
  cases d <;> decide +kernel

private theorem bin016 (d : Bool) :
    caseQMass d 0 112 16 ≤ (massTable d 16:ℝ) := by
  apply caseQMass_le_checked d 0 112 16 87 89 (massTable d 16)
    endpoint015.1 endpoint016.2
  cases d <;> decide +kernel

private theorem bin017 (d : Bool) :
    caseQMass d 0 112 17 ≤ (massTable d 17:ℝ) := by
  apply caseQMass_le_checked d 0 112 17 89 91 (massTable d 17)
    endpoint016.1 endpoint017.2
  cases d <;> decide +kernel

private theorem bin018 (d : Bool) :
    caseQMass d 0 112 18 ≤ (massTable d 18:ℝ) := by
  apply caseQMass_le_checked d 0 112 18 91 93 (massTable d 18)
    endpoint017.1 endpoint018.2
  cases d <;> decide +kernel

private theorem bin019 (d : Bool) :
    caseQMass d 0 112 19 ≤ (massTable d 19:ℝ) := by
  apply caseQMass_le_checked d 0 112 19 93 95 (massTable d 19)
    endpoint018.1 endpoint019.2
  cases d <;> decide +kernel

private theorem bin020 (d : Bool) :
    caseQMass d 0 112 20 ≤ (massTable d 20:ℝ) := by
  apply caseQMass_le_checked d 0 112 20 95 98 (massTable d 20)
    endpoint019.1 endpoint020.2
  cases d <;> decide +kernel

private theorem bin021 (d : Bool) :
    caseQMass d 0 112 21 ≤ (massTable d 21:ℝ) := by
  apply caseQMass_le_checked d 0 112 21 98 100 (massTable d 21)
    endpoint020.1 endpoint021.2
  cases d <;> decide +kernel

private theorem bin022 (d : Bool) :
    caseQMass d 0 112 22 ≤ (massTable d 22:ℝ) := by
  apply caseQMass_le_checked d 0 112 22 100 102 (massTable d 22)
    endpoint021.1 endpoint022.2
  cases d <;> decide +kernel

private theorem bin023 (d : Bool) :
    caseQMass d 0 112 23 ≤ (massTable d 23:ℝ) := by
  apply caseQMass_le_checked d 0 112 23 102 105 (massTable d 23)
    endpoint022.1 endpoint023.2
  cases d <;> decide +kernel

private theorem bin024 (d : Bool) :
    caseQMass d 0 112 24 ≤ (massTable d 24:ℝ) := by
  apply caseQMass_le_checked d 0 112 24 105 107 (massTable d 24)
    endpoint023.1 endpoint024.2
  cases d <;> decide +kernel

private theorem bin025 (d : Bool) :
    caseQMass d 0 112 25 ≤ (massTable d 25:ℝ) := by
  apply caseQMass_le_checked d 0 112 25 107 109 (massTable d 25)
    endpoint024.1 endpoint025.2
  cases d <;> decide +kernel

private theorem bin026 (d : Bool) :
    caseQMass d 0 112 26 ≤ (massTable d 26:ℝ) := by
  apply caseQMass_le_checked d 0 112 26 109 112 (massTable d 26)
    endpoint025.1 endpoint026.2
  cases d <;> decide +kernel

private theorem bin027 (d : Bool) :
    caseQMass d 0 112 27 ≤ (massTable d 27:ℝ) := by
  apply caseQMass_le_checked d 0 112 27 112 115 (massTable d 27)
    endpoint026.1 endpoint027.2
  cases d <;> decide +kernel

private theorem bin028 (d : Bool) :
    caseQMass d 0 112 28 ≤ (massTable d 28:ℝ) := by
  apply caseQMass_le_checked d 0 112 28 115 117 (massTable d 28)
    endpoint027.1 endpoint028.2
  cases d <;> decide +kernel

private theorem bin029 (d : Bool) :
    caseQMass d 0 112 29 ≤ (massTable d 29:ℝ) := by
  apply caseQMass_le_checked d 0 112 29 117 120 (massTable d 29)
    endpoint028.1 endpoint029.2
  cases d <;> decide +kernel

private theorem bin030 (d : Bool) :
    caseQMass d 0 112 30 ≤ (massTable d 30:ℝ) := by
  apply caseQMass_le_checked d 0 112 30 120 123 (massTable d 30)
    endpoint029.1 endpoint030.2
  cases d <;> decide +kernel

private theorem bin031 (d : Bool) :
    caseQMass d 0 112 31 ≤ (massTable d 31:ℝ) := by
  apply caseQMass_le_checked d 0 112 31 123 126 (massTable d 31)
    endpoint030.1 endpoint031.2
  cases d <;> decide +kernel

private theorem bin032 (d : Bool) :
    caseQMass d 0 112 32 ≤ (massTable d 32:ℝ) := by
  apply caseQMass_le_checked d 0 112 32 126 129 (massTable d 32)
    endpoint031.1 endpoint032.2
  cases d <;> decide +kernel

private theorem bin033 (d : Bool) :
    caseQMass d 0 112 33 ≤ (massTable d 33:ℝ) := by
  apply caseQMass_le_checked d 0 112 33 129 132 (massTable d 33)
    endpoint032.1 endpoint033.2
  cases d <;> decide +kernel

private theorem bin034 (d : Bool) :
    caseQMass d 0 112 34 ≤ (massTable d 34:ℝ) := by
  apply caseQMass_le_checked d 0 112 34 132 135 (massTable d 34)
    endpoint033.1 endpoint034.2
  cases d <;> decide +kernel

private theorem bin035 (d : Bool) :
    caseQMass d 0 112 35 ≤ (massTable d 35:ℝ) := by
  apply caseQMass_le_checked d 0 112 35 135 138 (massTable d 35)
    endpoint034.1 endpoint035.2
  cases d <;> decide +kernel

private theorem bin036 (d : Bool) :
    caseQMass d 0 112 36 ≤ (massTable d 36:ℝ) := by
  apply caseQMass_le_checked d 0 112 36 138 141 (massTable d 36)
    endpoint035.1 endpoint036.2
  cases d <;> decide +kernel

private theorem bin037 (d : Bool) :
    caseQMass d 0 112 37 ≤ (massTable d 37:ℝ) := by
  apply caseQMass_le_checked d 0 112 37 141 144 (massTable d 37)
    endpoint036.1 endpoint037.2
  cases d <;> decide +kernel

private theorem bin038 (d : Bool) :
    caseQMass d 0 112 38 ≤ (massTable d 38:ℝ) := by
  apply caseQMass_le_checked d 0 112 38 144 148 (massTable d 38)
    endpoint037.1 endpoint038.2
  cases d <;> decide +kernel

private theorem bin039 (d : Bool) :
    caseQMass d 0 112 39 ≤ (massTable d 39:ℝ) := by
  apply caseQMass_le_checked d 0 112 39 148 151 (massTable d 39)
    endpoint038.1 endpoint039.2
  cases d <;> decide +kernel

private theorem bin040 (d : Bool) :
    caseQMass d 0 112 40 ≤ (massTable d 40:ℝ) := by
  apply caseQMass_le_checked d 0 112 40 151 155 (massTable d 40)
    endpoint039.1 endpoint040.2
  cases d <;> decide +kernel

private theorem bin041 (d : Bool) :
    caseQMass d 0 112 41 ≤ (massTable d 41:ℝ) := by
  apply caseQMass_le_checked d 0 112 41 155 158 (massTable d 41)
    endpoint040.1 endpoint041.2
  cases d <;> decide +kernel

private theorem bin042 (d : Bool) :
    caseQMass d 0 112 42 ≤ (massTable d 42:ℝ) := by
  apply caseQMass_le_checked d 0 112 42 158 162 (massTable d 42)
    endpoint041.1 endpoint042.2
  cases d <;> decide +kernel

private theorem bin043 (d : Bool) :
    caseQMass d 0 112 43 ≤ (massTable d 43:ℝ) := by
  apply caseQMass_le_checked d 0 112 43 162 166 (massTable d 43)
    endpoint042.1 endpoint043.2
  cases d <;> decide +kernel

private theorem bin044 (d : Bool) :
    caseQMass d 0 112 44 ≤ (massTable d 44:ℝ) := by
  apply caseQMass_le_checked d 0 112 44 166 170 (massTable d 44)
    endpoint043.1 endpoint044.2
  cases d <;> decide +kernel

private theorem bin045 (d : Bool) :
    caseQMass d 0 112 45 ≤ (massTable d 45:ℝ) := by
  apply caseQMass_le_checked d 0 112 45 170 174 (massTable d 45)
    endpoint044.1 endpoint045.2
  cases d <;> decide +kernel

private theorem bin046 (d : Bool) :
    caseQMass d 0 112 46 ≤ (massTable d 46:ℝ) := by
  apply caseQMass_le_checked d 0 112 46 174 178 (massTable d 46)
    endpoint045.1 endpoint046.2
  cases d <;> decide +kernel

private theorem bin047 (d : Bool) :
    caseQMass d 0 112 47 ≤ (massTable d 47:ℝ) := by
  apply caseQMass_le_checked d 0 112 47 178 182 (massTable d 47)
    endpoint046.1 endpoint047.2
  cases d <;> decide +kernel

private theorem bin048 (d : Bool) :
    caseQMass d 0 112 48 ≤ (massTable d 48:ℝ) := by
  apply caseQMass_le_checked d 0 112 48 182 186 (massTable d 48)
    endpoint047.1 endpoint048.2
  cases d <;> decide +kernel

private theorem bin049 (d : Bool) :
    caseQMass d 0 112 49 ≤ (massTable d 49:ℝ) := by
  apply caseQMass_le_checked d 0 112 49 186 191 (massTable d 49)
    endpoint048.1 endpoint049.2
  cases d <;> decide +kernel

private theorem bin050 (d : Bool) :
    caseQMass d 0 112 50 ≤ (massTable d 50:ℝ) := by
  apply caseQMass_le_checked d 0 112 50 191 195 (massTable d 50)
    endpoint049.1 endpoint050.2
  cases d <;> decide +kernel

private theorem bin051 (d : Bool) :
    caseQMass d 0 112 51 ≤ (massTable d 51:ℝ) := by
  apply caseQMass_le_checked d 0 112 51 195 200 (massTable d 51)
    endpoint050.1 endpoint051.2
  cases d <;> decide +kernel

private theorem bin052 (d : Bool) :
    caseQMass d 0 112 52 ≤ (massTable d 52:ℝ) := by
  apply caseQMass_le_checked d 0 112 52 200 204 (massTable d 52)
    endpoint051.1 endpoint052.2
  cases d <;> decide +kernel

private theorem bin053 (d : Bool) :
    caseQMass d 0 112 53 ≤ (massTable d 53:ℝ) := by
  apply caseQMass_le_checked d 0 112 53 204 209 (massTable d 53)
    endpoint052.1 endpoint053.2
  cases d <;> decide +kernel

private theorem bin054 (d : Bool) :
    caseQMass d 0 112 54 ≤ (massTable d 54:ℝ) := by
  apply caseQMass_le_checked d 0 112 54 209 214 (massTable d 54)
    endpoint053.1 endpoint054.2
  cases d <;> decide +kernel

private theorem bin055 (d : Bool) :
    caseQMass d 0 112 55 ≤ (massTable d 55:ℝ) := by
  apply caseQMass_le_checked d 0 112 55 214 219 (massTable d 55)
    endpoint054.1 endpoint055.2
  cases d <;> decide +kernel

private theorem bin056 (d : Bool) :
    caseQMass d 0 112 56 ≤ (massTable d 56:ℝ) := by
  apply caseQMass_le_checked d 0 112 56 219 224 (massTable d 56)
    endpoint055.1 endpoint056.2
  cases d <;> decide +kernel

private theorem bin057 (d : Bool) :
    caseQMass d 0 112 57 ≤ (massTable d 57:ℝ) := by
  apply caseQMass_le_checked d 0 112 57 224 229 (massTable d 57)
    endpoint056.1 endpoint057.2
  cases d <;> decide +kernel

private theorem bin058 (d : Bool) :
    caseQMass d 0 112 58 ≤ (massTable d 58:ℝ) := by
  apply caseQMass_le_checked d 0 112 58 229 235 (massTable d 58)
    endpoint057.1 endpoint058.2
  cases d <;> decide +kernel

private theorem bin059 (d : Bool) :
    caseQMass d 0 112 59 ≤ (massTable d 59:ℝ) := by
  apply caseQMass_le_checked d 0 112 59 235 240 (massTable d 59)
    endpoint058.1 endpoint059.2
  cases d <;> decide +kernel

private theorem bin060 (d : Bool) :
    caseQMass d 0 112 60 ≤ (massTable d 60:ℝ) := by
  apply caseQMass_le_checked d 0 112 60 240 246 (massTable d 60)
    endpoint059.1 endpoint060.2
  cases d <;> decide +kernel

private theorem bin061 (d : Bool) :
    caseQMass d 0 112 61 ≤ (massTable d 61:ℝ) := by
  apply caseQMass_le_checked d 0 112 61 246 251 (massTable d 61)
    endpoint060.1 endpoint061.2
  cases d <;> decide +kernel

private theorem bin062 (d : Bool) :
    caseQMass d 0 112 62 ≤ (massTable d 62:ℝ) := by
  apply caseQMass_le_checked d 0 112 62 251 257 (massTable d 62)
    endpoint061.1 endpoint062.2
  cases d <;> decide +kernel

private theorem bin063 (d : Bool) :
    caseQMass d 0 112 63 ≤ (massTable d 63:ℝ) := by
  apply caseQMass_le_checked d 0 112 63 257 263 (massTable d 63)
    endpoint062.1 endpoint063.2
  cases d <;> decide +kernel

private theorem bin064 (d : Bool) :
    caseQMass d 0 112 64 ≤ (massTable d 64:ℝ) := by
  apply caseQMass_le_checked d 0 112 64 263 269 (massTable d 64)
    endpoint063.1 endpoint064.2
  cases d <;> decide +kernel

private theorem bin065 (d : Bool) :
    caseQMass d 0 112 65 ≤ (massTable d 65:ℝ) := by
  apply caseQMass_le_checked d 0 112 65 269 276 (massTable d 65)
    endpoint064.1 endpoint065.2
  cases d <;> decide +kernel

private theorem bin066 (d : Bool) :
    caseQMass d 0 112 66 ≤ (massTable d 66:ℝ) := by
  apply caseQMass_le_checked d 0 112 66 276 282 (massTable d 66)
    endpoint065.1 endpoint066.2
  cases d <;> decide +kernel

private theorem bin067 (d : Bool) :
    caseQMass d 0 112 67 ≤ (massTable d 67:ℝ) := by
  apply caseQMass_le_checked d 0 112 67 282 289 (massTable d 67)
    endpoint066.1 endpoint067.2
  cases d <;> decide +kernel

private theorem bin068 (d : Bool) :
    caseQMass d 0 112 68 ≤ (massTable d 68:ℝ) := by
  apply caseQMass_le_checked d 0 112 68 289 295 (massTable d 68)
    endpoint067.1 endpoint068.2
  cases d <;> decide +kernel

private theorem bin069 (d : Bool) :
    caseQMass d 0 112 69 ≤ (massTable d 69:ℝ) := by
  apply caseQMass_le_checked d 0 112 69 295 302 (massTable d 69)
    endpoint068.1 endpoint069.2
  cases d <;> decide +kernel

private theorem bin070 (d : Bool) :
    caseQMass d 0 112 70 ≤ (massTable d 70:ℝ) := by
  apply caseQMass_le_checked d 0 112 70 302 309 (massTable d 70)
    endpoint069.1 endpoint070.2
  cases d <;> decide +kernel

private theorem bin071 (d : Bool) :
    caseQMass d 0 112 71 ≤ (massTable d 71:ℝ) := by
  apply caseQMass_le_checked d 0 112 71 309 317 (massTable d 71)
    endpoint070.1 endpoint071.2
  cases d <;> decide +kernel

private theorem bin072 (d : Bool) :
    caseQMass d 0 112 72 ≤ (massTable d 72:ℝ) := by
  apply caseQMass_le_checked d 0 112 72 317 324 (massTable d 72)
    endpoint071.1 endpoint072.2
  cases d <;> decide +kernel

private theorem bin073 (d : Bool) :
    caseQMass d 0 112 73 ≤ (massTable d 73:ℝ) := by
  apply caseQMass_le_checked d 0 112 73 324 332 (massTable d 73)
    endpoint072.1 endpoint073.2
  cases d <;> decide +kernel

private theorem bin074 (d : Bool) :
    caseQMass d 0 112 74 ≤ (massTable d 74:ℝ) := by
  apply caseQMass_le_checked d 0 112 74 332 339 (massTable d 74)
    endpoint073.1 endpoint074.2
  cases d <;> decide +kernel

private theorem bin075 (d : Bool) :
    caseQMass d 0 112 75 ≤ (massTable d 75:ℝ) := by
  apply caseQMass_le_checked d 0 112 75 339 347 (massTable d 75)
    endpoint074.1 endpoint075.2
  cases d <;> decide +kernel

private theorem bin076 (d : Bool) :
    caseQMass d 0 112 76 ≤ (massTable d 76:ℝ) := by
  apply caseQMass_le_checked d 0 112 76 347 355 (massTable d 76)
    endpoint075.1 endpoint076.2
  cases d <;> decide +kernel

private theorem bin077 (d : Bool) :
    caseQMass d 0 112 77 ≤ (massTable d 77:ℝ) := by
  apply caseQMass_le_checked d 0 112 77 355 364 (massTable d 77)
    endpoint076.1 endpoint077.2
  cases d <;> decide +kernel

private theorem bin078 (d : Bool) :
    caseQMass d 0 112 78 ≤ (massTable d 78:ℝ) := by
  apply caseQMass_le_checked d 0 112 78 364 372 (massTable d 78)
    endpoint077.1 endpoint078.2
  cases d <;> decide +kernel

private theorem bin079 (d : Bool) :
    caseQMass d 0 112 79 ≤ (massTable d 79:ℝ) := by
  apply caseQMass_le_checked d 0 112 79 372 381 (massTable d 79)
    endpoint078.1 endpoint079.2
  cases d <;> decide +kernel

private theorem bin080 (d : Bool) :
    caseQMass d 0 112 80 ≤ (massTable d 80:ℝ) := by
  apply caseQMass_le_checked d 0 112 80 381 390 (massTable d 80)
    endpoint079.1 endpoint080.2
  cases d <;> decide +kernel

private theorem bin081 (d : Bool) :
    caseQMass d 0 112 81 ≤ (massTable d 81:ℝ) := by
  apply caseQMass_le_checked d 0 112 81 390 399 (massTable d 81)
    endpoint080.1 endpoint081.2
  cases d <;> decide +kernel

private theorem bin082 (d : Bool) :
    caseQMass d 0 112 82 ≤ (massTable d 82:ℝ) := by
  apply caseQMass_le_checked d 0 112 82 399 408 (massTable d 82)
    endpoint081.1 endpoint082.2
  cases d <;> decide +kernel

private theorem bin083 (d : Bool) :
    caseQMass d 0 112 83 ≤ (massTable d 83:ℝ) := by
  apply caseQMass_le_checked d 0 112 83 408 418 (massTable d 83)
    endpoint082.1 endpoint083.2
  cases d <;> decide +kernel

private theorem bin084 (d : Bool) :
    caseQMass d 0 112 84 ≤ (massTable d 84:ℝ) := by
  apply caseQMass_le_checked d 0 112 84 418 427 (massTable d 84)
    endpoint083.1 endpoint084.2
  cases d <;> decide +kernel

private theorem bin085 (d : Bool) :
    caseQMass d 0 112 85 ≤ (massTable d 85:ℝ) := by
  apply caseQMass_le_checked d 0 112 85 427 437 (massTable d 85)
    endpoint084.1 endpoint085.2
  cases d <;> decide +kernel

private theorem bin086 (d : Bool) :
    caseQMass d 0 112 86 ≤ (massTable d 86:ℝ) := by
  apply caseQMass_le_checked d 0 112 86 437 447 (massTable d 86)
    endpoint085.1 endpoint086.2
  cases d <;> decide +kernel

private theorem bin087 (d : Bool) :
    caseQMass d 0 112 87 ≤ (massTable d 87:ℝ) := by
  apply caseQMass_le_checked d 0 112 87 447 458 (massTable d 87)
    endpoint086.1 endpoint087.2
  cases d <;> decide +kernel

private theorem bin088 (d : Bool) :
    caseQMass d 0 112 88 ≤ (massTable d 88:ℝ) := by
  apply caseQMass_le_checked d 0 112 88 458 469 (massTable d 88)
    endpoint087.1 endpoint088.2
  cases d <;> decide +kernel

private theorem bin089 (d : Bool) :
    caseQMass d 0 112 89 ≤ (massTable d 89:ℝ) := by
  apply caseQMass_le_checked d 0 112 89 469 479 (massTable d 89)
    endpoint088.1 endpoint089.2
  cases d <;> decide +kernel

private theorem bin090 (d : Bool) :
    caseQMass d 0 112 90 ≤ (massTable d 90:ℝ) := by
  apply caseQMass_le_checked d 0 112 90 479 491 (massTable d 90)
    endpoint089.1 endpoint090.2
  cases d <;> decide +kernel

private theorem bin091 (d : Bool) :
    caseQMass d 0 112 91 ≤ (massTable d 91:ℝ) := by
  apply caseQMass_le_checked d 0 112 91 491 502 (massTable d 91)
    endpoint090.1 endpoint091.2
  cases d <;> decide +kernel

private theorem bin092 (d : Bool) :
    caseQMass d 0 112 92 ≤ (massTable d 92:ℝ) := by
  apply caseQMass_le_checked d 0 112 92 502 514 (massTable d 92)
    endpoint091.1 endpoint092.2
  cases d <;> decide +kernel

private theorem bin093 (d : Bool) :
    caseQMass d 0 112 93 ≤ (massTable d 93:ℝ) := by
  apply caseQMass_le_checked d 0 112 93 514 526 (massTable d 93)
    endpoint092.1 endpoint093.2
  cases d <;> decide +kernel

private theorem bin094 (d : Bool) :
    caseQMass d 0 112 94 ≤ (massTable d 94:ℝ) := by
  apply caseQMass_le_checked d 0 112 94 526 538 (massTable d 94)
    endpoint093.1 endpoint094.2
  cases d <;> decide +kernel

private theorem bin095 (d : Bool) :
    caseQMass d 0 112 95 ≤ (massTable d 95:ℝ) := by
  apply caseQMass_le_checked d 0 112 95 538 551 (massTable d 95)
    endpoint094.1 endpoint095.2
  cases d <;> decide +kernel

private theorem bin096 (d : Bool) :
    caseQMass d 0 112 96 ≤ (massTable d 96:ℝ) := by
  apply caseQMass_le_checked d 0 112 96 551 563 (massTable d 96)
    endpoint095.1 endpoint096.2
  cases d <;> decide +kernel

private theorem bin097 (d : Bool) :
    caseQMass d 0 112 97 ≤ (massTable d 97:ℝ) := by
  apply caseQMass_le_checked d 0 112 97 563 576 (massTable d 97)
    endpoint096.1 endpoint097.2
  cases d <;> decide +kernel

private theorem bin098 (d : Bool) :
    caseQMass d 0 112 98 ≤ (massTable d 98:ℝ) := by
  apply caseQMass_le_checked d 0 112 98 576 590 (massTable d 98)
    endpoint097.1 endpoint098.2
  cases d <;> decide +kernel

private theorem bin099 (d : Bool) :
    caseQMass d 0 112 99 ≤ (massTable d 99:ℝ) := by
  apply caseQMass_le_checked d 0 112 99 590 604 (massTable d 99)
    endpoint098.1 endpoint099.2
  cases d <;> decide +kernel

private theorem bin100 (d : Bool) :
    caseQMass d 0 112 100 ≤ (massTable d 100:ℝ) := by
  apply caseQMass_le_checked d 0 112 100 604 618 (massTable d 100)
    endpoint099.1 endpoint100.2
  cases d <;> decide +kernel

private theorem bin101 (d : Bool) :
    caseQMass d 0 112 101 ≤ (massTable d 101:ℝ) := by
  apply caseQMass_le_checked d 0 112 101 618 632 (massTable d 101)
    endpoint100.1 endpoint101.2
  cases d <;> decide +kernel

private theorem bin102 (d : Bool) :
    caseQMass d 0 112 102 ≤ (massTable d 102:ℝ) := by
  apply caseQMass_le_checked d 0 112 102 632 647 (massTable d 102)
    endpoint101.1 endpoint102.2
  cases d <;> decide +kernel

private theorem bin103 (d : Bool) :
    caseQMass d 0 112 103 ≤ (massTable d 103:ℝ) := by
  apply caseQMass_le_checked d 0 112 103 647 662 (massTable d 103)
    endpoint102.1 endpoint103.2
  cases d <;> decide +kernel

private theorem bin104 (d : Bool) :
    caseQMass d 0 112 104 ≤ (massTable d 104:ℝ) := by
  apply caseQMass_le_checked d 0 112 104 662 677 (massTable d 104)
    endpoint103.1 endpoint104.2
  cases d <;> decide +kernel

private theorem bin105 (d : Bool) :
    caseQMass d 0 112 105 ≤ (massTable d 105:ℝ) := by
  apply caseQMass_le_checked d 0 112 105 677 693 (massTable d 105)
    endpoint104.1 endpoint105.2
  cases d <;> decide +kernel

private theorem bin106 (d : Bool) :
    caseQMass d 0 112 106 ≤ (massTable d 106:ℝ) := by
  apply caseQMass_le_checked d 0 112 106 693 709 (massTable d 106)
    endpoint105.1 endpoint106.2
  cases d <;> decide +kernel

private theorem bin107 (d : Bool) :
    caseQMass d 0 112 107 ≤ (massTable d 107:ℝ) := by
  apply caseQMass_le_checked d 0 112 107 709 726 (massTable d 107)
    endpoint106.1 endpoint107.2
  cases d <;> decide +kernel

private theorem bin108 (d : Bool) :
    caseQMass d 0 112 108 ≤ (massTable d 108:ℝ) := by
  apply caseQMass_le_checked d 0 112 108 726 743 (massTable d 108)
    endpoint107.1 endpoint108.2
  cases d <;> decide +kernel

private theorem bin109 (d : Bool) :
    caseQMass d 0 112 109 ≤ (massTable d 109:ℝ) := by
  apply caseQMass_le_checked d 0 112 109 743 760 (massTable d 109)
    endpoint108.1 endpoint109.2
  cases d <;> decide +kernel

private theorem bin110 (d : Bool) :
    caseQMass d 0 112 110 ≤ (massTable d 110:ℝ) := by
  apply caseQMass_le_checked d 0 112 110 760 778 (massTable d 110)
    endpoint109.1 endpoint110.2
  cases d <;> decide +kernel

private theorem bin111 (d : Bool) :
    caseQMass d 0 112 111 ≤ (massTable d 111:ℝ) := by
  apply caseQMass_le_checked d 0 112 111 778 796 (massTable d 111)
    endpoint110.1 endpoint111.2
  cases d <;> decide +kernel

private theorem bin112 (d : Bool) :
    caseQMass d 0 112 112 ≤ (massTable d 112:ℝ) := by
  apply caseQMass_le_checked d 0 112 112 796 814 (massTable d 112)
    endpoint111.1 endpoint112.2
  cases d <;> decide +kernel

private theorem block001 (d : Bool) (k : ℕ) (hk : k ∈ Finset.Icc 1 28) :
    caseQMass d 0 112 k ≤ (massTable d k:ℝ) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
  interval_cases k
  · exact bin001 d
  · exact bin002 d
  · exact bin003 d
  · exact bin004 d
  · exact bin005 d
  · exact bin006 d
  · exact bin007 d
  · exact bin008 d
  · exact bin009 d
  · exact bin010 d
  · exact bin011 d
  · exact bin012 d
  · exact bin013 d
  · exact bin014 d
  · exact bin015 d
  · exact bin016 d
  · exact bin017 d
  · exact bin018 d
  · exact bin019 d
  · exact bin020 d
  · exact bin021 d
  · exact bin022 d
  · exact bin023 d
  · exact bin024 d
  · exact bin025 d
  · exact bin026 d
  · exact bin027 d
  · exact bin028 d

private theorem block029 (d : Bool) (k : ℕ) (hk : k ∈ Finset.Icc 29 56) :
    caseQMass d 0 112 k ≤ (massTable d k:ℝ) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
  interval_cases k
  · exact bin029 d
  · exact bin030 d
  · exact bin031 d
  · exact bin032 d
  · exact bin033 d
  · exact bin034 d
  · exact bin035 d
  · exact bin036 d
  · exact bin037 d
  · exact bin038 d
  · exact bin039 d
  · exact bin040 d
  · exact bin041 d
  · exact bin042 d
  · exact bin043 d
  · exact bin044 d
  · exact bin045 d
  · exact bin046 d
  · exact bin047 d
  · exact bin048 d
  · exact bin049 d
  · exact bin050 d
  · exact bin051 d
  · exact bin052 d
  · exact bin053 d
  · exact bin054 d
  · exact bin055 d
  · exact bin056 d

private theorem block057 (d : Bool) (k : ℕ) (hk : k ∈ Finset.Icc 57 84) :
    caseQMass d 0 112 k ≤ (massTable d k:ℝ) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
  interval_cases k
  · exact bin057 d
  · exact bin058 d
  · exact bin059 d
  · exact bin060 d
  · exact bin061 d
  · exact bin062 d
  · exact bin063 d
  · exact bin064 d
  · exact bin065 d
  · exact bin066 d
  · exact bin067 d
  · exact bin068 d
  · exact bin069 d
  · exact bin070 d
  · exact bin071 d
  · exact bin072 d
  · exact bin073 d
  · exact bin074 d
  · exact bin075 d
  · exact bin076 d
  · exact bin077 d
  · exact bin078 d
  · exact bin079 d
  · exact bin080 d
  · exact bin081 d
  · exact bin082 d
  · exact bin083 d
  · exact bin084 d

private theorem block085 (d : Bool) (k : ℕ) (hk : k ∈ Finset.Icc 85 112) :
    caseQMass d 0 112 k ≤ (massTable d k:ℝ) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
  interval_cases k
  · exact bin085 d
  · exact bin086 d
  · exact bin087 d
  · exact bin088 d
  · exact bin089 d
  · exact bin090 d
  · exact bin091 d
  · exact bin092 d
  · exact bin093 d
  · exact bin094 d
  · exact bin095 d
  · exact bin096 d
  · exact bin097 d
  · exact bin098 d
  · exact bin099 d
  · exact bin100 d
  · exact bin101 d
  · exact bin102 d
  · exact bin103 d
  · exact bin104 d
  · exact bin105 d
  · exact bin106 d
  · exact bin107 d
  · exact bin108 d
  · exact bin109 d
  · exact bin110 d
  · exact bin111 d
  · exact bin112 d

/-- All original bins, in both divisor cases; no caller-supplied prime list. -/
theorem qmass_checked (d : Bool) (k : ℕ) (hk : k ∈ Finset.Icc 1 112) :
    caseQMass d 0 112 k ≤ (massTable d k:ℝ) := by
  have hb := Finset.mem_Icc.mp hk

  by_cases h1 : k ≤ 28
  · exact block001 d k (Finset.mem_Icc.mpr ⟨by omega,h1⟩)

  by_cases h29 : k ≤ 56
  · exact block029 d k (Finset.mem_Icc.mpr ⟨by omega,h29⟩)

  by_cases h57 : k ≤ 84
  · exact block057 d k (Finset.mem_Icc.mpr ⟨by omega,h57⟩)

  exact block085 d k (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)

end TripleRun1QMassGroup0435
