import Instances
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace Friedman.Test
theorem tab22 : HeightTable 22 36 := tableOK (by native_decide)
theorem tab23 : HeightTable 23 39 := tableOK (by native_decide)
theorem tab25 : HeightTable 25 45 := tableOK (by native_decide)
theorem tab26 : HeightTable 26 47 := tableOK (by native_decide)
theorem tab27 : HeightTable 27 44 := tableOK (by native_decide)
theorem tab29 : HeightTable 29 44 := tableOK (by native_decide)
theorem tab31 : HeightTable 31 51 := tableOK (by native_decide)
theorem tab32 : HeightTable 32 42 := tableOK (by native_decide)
theorem tab33 : HeightTable 33 62 := tableOK (by native_decide)
theorem tab34 : HeightTable 34 46 := tableOK (by native_decide)
theorem tab36 : HeightTable 36 65 := tableOK (by native_decide)
theorem tab37 : HeightTable 37 47 := tableOK (by native_decide)
theorem tab41 : HeightTable 41 62 := tableOK (by native_decide)
theorem tab43 : HeightTable 43 57 := tableOK (by native_decide)
theorem tab45 : HeightTable 45 80 := tableOK (by native_decide)
theorem tab47 : HeightTable 47 60 := tableOK (by native_decide)
theorem tab49 : HeightTable 49 62 := tableOK (by native_decide)
theorem tab53 : HeightTable 53 71 := tableOK (by native_decide)
theorem tab61 : HeightTable 61 78 := tableOK (by native_decide)
def r0_23 := single 23 47988
theorem r0_23_ok : RowCode 1103724 23 47988 1871532 r0_23 := leaf 23 47988 39 (by decide) (by decide) (by decide +kernel) (productOK [31, 36, 43] (by native_decide)) tab23
def r0_31 := single 31 35604
theorem r0_31_ok : RowCode 1103724 31 35604 1815804 r0_31 := leaf 31 35604 51 (by decide) (by decide) (by decide +kernel) (productOK [23, 36, 43] (by native_decide)) tab31
def r0_36 := single 36 30659
theorem r0_36_ok : RowCode 1103724 36 30659 1992835 r0_36 := leaf 36 30659 65 (by decide) (by decide) (by decide +kernel) (productOK [23, 31, 43] (by native_decide)) tab36
def r0_43 := single 43 25668
theorem r0_43_ok : RowCode 1103724 43 25668 1463076 r0_43 := leaf 43 25668 57 (by decide) (by decide) (by decide +kernel) (productOK [23, 31, 36] (by native_decide)) tab43
def r0_1548 := r0_36 ++ r0_43
theorem r0_1548_ok : RowCode 1103724 1548 713 3455911 r0_1548 := RowCode.join (a := 36) (b := 43) (d := 713) (by decide +kernel) r0_36_ok r0_43_ok (apartOK (by native_decide))
def r0_47988 := r0_31 ++ r0_1548
theorem r0_47988_ok : RowCode 1103724 47988 23 5271715 r0_47988 := RowCode.join (a := 31) (b := 1548) (d := 23) (by decide +kernel) r0_31_ok r0_1548_ok (apartOK (by native_decide))
def r0_1103724 := r0_23 ++ r0_47988
theorem r0_1103724_ok : RowCode 1103724 1103724 1 7143247 r0_1103724 := RowCode.join (a := 23) (b := 47988) (d := 1) (by decide +kernel) r0_23_ok r0_47988_ok (apartOK (by native_decide))
def b0_0 : List Nat := []
theorem b0_0_ok : ReserveCode 1103724 0 b0_0 := ReserveCode.zero
def s0_0 : List Nat := [6192, 7740, 10836, 17028, 27864, 37152, 38700, 44892, 66564, 82044, 105264, 111456, 119196, 134676, 148608, 201240, 246132, 328176, 529416, 574308]
def b0_1 := b0_0 ++ s0_0
theorem b0_1_ok : ReserveCode 1103724 1 b0_1 := addSpare 1548 23 31 s0_0 b0_0_ok (by decide) (by decide) (productOK [36, 43] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def s0_1 : List Nat := [6665, 7998, 10664, 13330, 15996, 21328, 26660, 34658, 35991, 37324, 42656, 49321, 63984, 78647, 170624, 185287, 249271, 355911, 498542, 605182]
def b0_2 := b0_1 ++ s0_1
theorem b0_2_ok : ReserveCode 1103724 2 b0_2 := addSpare 1333 23 36 s0_1 b0_1_ok (by decide) (by decide) (productOK [31, 43] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def s0_2 : List Nat := [4464, 11160, 12276, 16740, 18972, 21204, 26784, 29016, 34596, 37944, 41292, 49104, 53568, 64728, 66960, 137268, 193068, 257796, 330336, 515592, 588132]
def b0_3 := b0_2 ++ s0_2
theorem b0_3_ok : ReserveCode 1103724 3 b0_3 := addSpare 1116 23 43 s0_2 b0_2_ok (by decide) (by decide) (productOK [31, 36] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def s0_3 : List Nat := [4945, 13846, 18791, 19780, 22747, 23736, 46483, 52417, 66263, 69230, 72197, 141427, 190877, 257140, 332304, 514280, 589444]
def b0_4 := b0_3 ++ s0_3
theorem b0_4_ok : ReserveCode 1103724 4 b0_4 := addSpare 989 31 36 s0_3 b0_3_ok (by decide) (by decide) (productOK [23, 43] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def s0_4 : List Nat := [14904, 18216, 27324, 32292, 38088, 50508, 52992, 67896, 75348, 86112, 96048, 100188, 114264, 161460, 210312, 221076, 236808, 247572, 457884, 645840]
def b0_5 := b0_4 ++ s0_4
theorem b0_5_ok : ReserveCode 1103724 5 b0_5 := addSpare 828 31 43 s0_4 b0_4_ok (by decide) (by decide) (productOK [23, 36] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def sizes0 := 1103724 :: (r0_1103724 ++ b0_5)
theorem strip0 : StripCode 8000000 8800000 1103724 sizes0 :=
  ⟨7143247,5,r0_1103724,b0_5,r0_1103724_ok,b0_5_ok,by decide,by decide,by decide,by decide,
    (productOK [23, 31, 36, 43] (by native_decide)),(apartOK (by native_decide)),by native_decide,by native_decide,rfl⟩
def r1_26 := single 26 57387
theorem r1_26_ok : RowCode 1492062 26 57387 2697189 r1_26 := leaf 26 57387 47 (by decide) (by decide) (by decide +kernel) (productOK [33, 37, 47] (by native_decide)) tab26
def r1_33 := single 33 45214
theorem r1_33_ok : RowCode 1492062 33 45214 2803268 r1_33 := leaf 33 45214 62 (by decide) (by decide) (by decide +kernel) (productOK [26, 37, 47] (by native_decide)) tab33
def r1_37 := single 37 40326
theorem r1_37_ok : RowCode 1492062 37 40326 1895322 r1_37 := leaf 37 40326 47 (by decide) (by decide) (by decide +kernel) (productOK [26, 33, 47] (by native_decide)) tab37
def r1_47 := single 47 31746
theorem r1_47_ok : RowCode 1492062 47 31746 1904760 r1_47 := leaf 47 31746 60 (by decide) (by decide) (by decide +kernel) (productOK [26, 33, 37] (by native_decide)) tab47
def r1_1739 := r1_37 ++ r1_47
theorem r1_1739_ok : RowCode 1492062 1739 858 3800082 r1_1739 := RowCode.join (a := 37) (b := 47) (d := 858) (by decide +kernel) r1_37_ok r1_47_ok (apartOK (by native_decide))
def r1_57387 := r1_33 ++ r1_1739
theorem r1_57387_ok : RowCode 1492062 57387 26 6603350 r1_57387 := RowCode.join (a := 33) (b := 1739) (d := 26) (by decide +kernel) r1_33_ok r1_1739_ok (apartOK (by native_decide))
def r1_1492062 := r1_26 ++ r1_57387
theorem r1_1492062_ok : RowCode 1492062 1492062 1 9300539 r1_1492062 := RowCode.join (a := 26) (b := 57387) (d := 1) (by decide +kernel) r1_26_ok r1_57387_ok (apartOK (by native_decide))
def b1_0 : List Nat := []
theorem b1_0_ok : ReserveCode 1492062 0 b1_0 := ReserveCode.zero
def s1_0 : List Nat := [5217, 8695, 10434, 12173, 13912, 19129, 20868, 24346, 33041, 43475, 62604, 86950, 97384, 130425, 159988, 222592, 252155, 382580, 474747, 634735, 857327]
def b1_1 := b1_0 ++ s1_0
theorem b1_1_ok : ReserveCode 1492062 1 b1_1 := addSpare 1739 26 33 s1_0 b1_0_ok (by decide) (by decide) (productOK [37, 47] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def s1_1 : List Nat := [23265, 43428, 51183, 94611, 134937, 138039, 145794, 158202, 181467, 196977, 293139, 342771, 428076, 721215, 770847]
def b1_2 := b1_1 ++ s1_1
theorem b1_2_ok : ReserveCode 1492062 2 b1_2 := addSpare 1551 26 37 s1_1 b1_1_ok (by decide) (by decide) (productOK [33, 47] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def s1_2 : List Nat := [1221, 3663, 9768, 13431, 14652, 17094, 20757, 37851, 68376, 73260, 87912, 89133, 90354, 91575, 179487, 250305, 361416, 429792, 700854, 791208]
def b1_3 := b1_2 ++ s1_2
theorem b1_3_ok : ReserveCode 1492062 3 b1_3 := addSpare 1221 26 47 s1_2 b1_2_ok (by decide) (by decide) (productOK [33, 37] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def sizes1 := 1492062 :: (r1_1492062 ++ b1_3)
theorem strip1 : StripCode 8000000 8800000 1492062 sizes1 :=
  ⟨9300539,3,r1_1492062,b1_3,r1_1492062_ok,b1_3_ok,by decide,by decide,by decide,by decide,
    (productOK [26, 33, 37, 47] (by native_decide)),(apartOK (by native_decide)),by native_decide,by native_decide,rfl⟩
def r2_25 := single 25 54978
theorem r2_25_ok : RowCode 1374450 25 54978 2474010 r2_25 := leaf 25 54978 45 (by decide) (by decide) (by decide +kernel) (productOK [33, 34, 49] (by native_decide)) tab25
def r2_33 := single 33 41650
theorem r2_33_ok : RowCode 1374450 33 41650 2582300 r2_33 := leaf 33 41650 62 (by decide) (by decide) (by decide +kernel) (productOK [25, 34, 49] (by native_decide)) tab33
def r2_34 := single 34 40425
theorem r2_34_ok : RowCode 1374450 34 40425 1859550 r2_34 := leaf 34 40425 46 (by decide) (by decide) (by decide +kernel) (productOK [25, 33, 49] (by native_decide)) tab34
def r2_49 := single 49 28050
theorem r2_49_ok : RowCode 1374450 49 28050 1739100 r2_49 := leaf 49 28050 62 (by decide) (by decide) (by decide +kernel) (productOK [25, 33, 34] (by native_decide)) tab49
def r2_1666 := r2_34 ++ r2_49
theorem r2_1666_ok : RowCode 1374450 1666 825 3598650 r2_1666 := RowCode.join (a := 34) (b := 49) (d := 825) (by decide +kernel) r2_34_ok r2_49_ok (apartOK (by native_decide))
def r2_54978 := r2_33 ++ r2_1666
theorem r2_54978_ok : RowCode 1374450 54978 25 6180950 r2_54978 := RowCode.join (a := 33) (b := 1666) (d := 25) (by decide +kernel) r2_33_ok r2_1666_ok (apartOK (by native_decide))
def r2_1374450 := r2_25 ++ r2_54978
theorem r2_1374450_ok : RowCode 1374450 1374450 1 8654960 r2_1374450 := RowCode.join (a := 25) (b := 54978) (d := 1) (by decide +kernel) r2_25_ok r2_54978_ok (apartOK (by native_decide))
def b2_0 : List Nat := []
theorem b2_0_ok : ReserveCode 1374450 0 b2_0 := ReserveCode.zero
def s2_0 : List Nat := [14994, 18326, 19992, 21658, 28322, 34986, 38318, 43316, 56644, 71638, 78302, 134946, 153272, 209916, 228242, 363188, 438158, 573104, 801346]
def b2_1 := b2_0 ++ s2_0
theorem b2_1_ok : ReserveCode 1374450 1 b2_1 := addSpare 1666 25 33 s2_0 b2_0_ok (by decide) (by decide) (productOK [34, 49] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def s2_1 : List Nat := [1617, 4851, 19404, 25872, 27489, 29106, 30723, 37191, 42042, 46893, 51744, 53361, 59829, 71148, 79233, 90552, 169785, 221529, 331485, 391314, 651651, 722799]
def b2_2 := b2_1 ++ s2_1
theorem b2_2_ok : ReserveCode 1374450 2 b2_2 := addSpare 1617 25 34 s2_1 b2_1_ok (by decide) (by decide) (productOK [33, 49] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def s2_2 : List Nat := [6732, 10098, 13464, 25806, 39270, 52734, 53856, 66198, 71808, 78540, 85272, 173910, 184008, 194106, 314160, 324258, 368016, 682176, 692274]
def b2_3 := b2_2 ++ s2_2
theorem b2_3_ok : ReserveCode 1374450 3 b2_3 := addSpare 1122 25 49 s2_2 b2_2_ok (by decide) (by decide) (productOK [33, 34] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def s2_3 : List Nat := [6125, 17150, 23275, 24500, 28175, 29400, 57575, 64925, 82075, 85750, 89425, 93100, 175175, 236425, 318500, 411600, 644350, 730100]
def b2_4 := b2_3 ++ s2_3
theorem b2_4_ok : ReserveCode 1374450 4 b2_4 := addSpare 1225 33 34 s2_3 b2_3_ok (by decide) (by decide) (productOK [25, 49] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def sizes2 := 1374450 :: (r2_1374450 ++ b2_4)
theorem strip2 : StripCode 8000000 8800000 1374450 sizes2 :=
  ⟨8654960,4,r2_1374450,b2_4,r2_1374450_ok,b2_4_ok,by decide,by decide,by decide,by decide,
    (productOK [25, 33, 34, 49] (by native_decide)),(apartOK (by native_decide)),by native_decide,by native_decide,rfl⟩
def r3_25 := single 25 39962
theorem r3_25_ok : RowCode 999050 25 39962 1798290 r3_25 := leaf 25 39962 45 (by decide) (by decide) (by decide +kernel) (productOK [26, 29, 53] (by native_decide)) tab25
def r3_26 := single 26 38425
theorem r3_26_ok : RowCode 999050 26 38425 1805975 r3_26 := leaf 26 38425 47 (by decide) (by decide) (by decide +kernel) (productOK [25, 29, 53] (by native_decide)) tab26
def r3_29 := single 29 34450
theorem r3_29_ok : RowCode 999050 29 34450 1515800 r3_29 := leaf 29 34450 44 (by decide) (by decide) (by decide +kernel) (productOK [25, 26, 53] (by native_decide)) tab29
def r3_53 := single 53 18850
theorem r3_53_ok : RowCode 999050 53 18850 1338350 r3_53 := leaf 53 18850 71 (by decide) (by decide) (by decide +kernel) (productOK [25, 26, 29] (by native_decide)) tab53
def r3_1537 := r3_29 ++ r3_53
theorem r3_1537_ok : RowCode 999050 1537 650 2854150 r3_1537 := RowCode.join (a := 29) (b := 53) (d := 650) (by decide +kernel) r3_29_ok r3_53_ok (apartOK (by native_decide))
def r3_39962 := r3_26 ++ r3_1537
theorem r3_39962_ok : RowCode 999050 39962 25 4660125 r3_39962 := RowCode.join (a := 26) (b := 1537) (d := 25) (by decide +kernel) r3_26_ok r3_1537_ok (apartOK (by native_decide))
def r3_999050 := r3_25 ++ r3_39962
theorem r3_999050_ok : RowCode 999050 999050 1 6458415 r3_999050 := RowCode.join (a := 25) (b := 39962) (d := 1) (by decide +kernel) r3_25_ok r3_39962_ok (apartOK (by native_decide))
def b3_0 : List Nat := []
theorem b3_0_ok : ReserveCode 999050 0 b3_0 := ReserveCode.zero
def s3_0 : List Nat := [1537, 6148, 7685, 13833, 19981, 21518, 23055, 24592, 30740, 44573, 99905, 144478, 175218, 198273, 205958, 213643, 221328, 419601, 579449]
def b3_1 := b3_0 ++ s3_0
theorem b3_1_ok : ReserveCode 999050 1 b3_1 := addSpare 1537 25 26 s3_0 b3_0_ok (by decide) (by decide) (productOK [29, 53] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def s3_1 : List Nat := [2756, 4134, 8268, 11024, 12402, 15158, 17914, 19292, 20670, 23426, 26182, 30316, 37206, 45474, 50986, 59254, 63388, 126776, 173628, 232882, 300404, 465764, 533286]
def b3_2 := b3_1 ++ s3_1
theorem b3_2_ok : ReserveCode 999050 2 b3_2 := addSpare 1378 25 29 s3_1 b3_1_ok (by decide) (by decide) (productOK [26, 53] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def s3_2 : List Nat := [2262, 3016, 3770, 6786, 9048, 9802, 12064, 12818, 16588, 18096, 24882, 27144, 36946, 52780, 55042, 57304, 59566, 61828, 116870, 174174, 238264, 291044, 469742, 529308]
def b3_3 := b3_2 ++ s3_2
theorem b3_3_ok : ReserveCode 999050 3 b3_3 := addSpare 754 25 53 s3_2 b3_2_ok (by decide) (by decide) (productOK [26, 29] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def s3_3 : List Nat := [1325, 3975, 6625, 7950, 9275, 10600, 14575, 18550, 19875, 21200, 22525, 26500, 30475, 49025, 51675, 87450, 90100, 139125, 177550, 226575, 316675, 455800, 543250]
def b3_4 := b3_3 ++ s3_3
theorem b3_4_ok : ReserveCode 999050 4 b3_4 := addSpare 1325 26 29 s3_3 b3_3_ok (by decide) (by decide) (productOK [25, 53] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def s3_4 : List Nat := [2175, 2900, 3625, 5075, 5800, 6525, 7975, 9425, 11600, 12325, 23925, 45675, 54375, 59450, 60175, 63800, 64525, 123975, 174000, 233450, 297975, 467625, 531425]
def b3_5 := b3_4 ++ s3_4
theorem b3_5_ok : ReserveCode 999050 5 b3_5 := addSpare 725 26 53 s3_4 b3_4_ok (by decide) (by decide) (productOK [25, 29] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def s3_5 : List Nat := [650, 3900, 7150, 7800, 14950, 22750, 26000, 29900, 33800, 63700, 119600, 120250, 151450, 152100, 271700, 303550, 423800, 575250]
def b3_6 := b3_5 ++ s3_5
theorem b3_6_ok : ReserveCode 999050 6 b3_6 := addSpare 650 29 53 s3_5 b3_5_ok (by decide) (by decide) (productOK [25, 26] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def sizes3 := 999050 :: (r3_999050 ++ b3_6)
theorem strip3 : StripCode 8000000 8800000 999050 sizes3 :=
  ⟨6458415,6,r3_999050,b3_6,r3_999050_ok,b3_6_ok,by decide,by decide,by decide,by decide,
    (productOK [25, 26, 29, 53] (by native_decide)),(apartOK (by native_decide)),by native_decide,by native_decide,rfl⟩
def r4_22 := single 22 67527
theorem r4_22_ok : RowCode 1485594 22 67527 2430972 r4_22 := leaf 22 67527 36 (by decide) (by decide) (by decide +kernel) (productOK [27, 41, 61] (by native_decide)) tab22
def r4_27 := single 27 55022
theorem r4_27_ok : RowCode 1485594 27 55022 2420968 r4_27 := leaf 27 55022 44 (by decide) (by decide) (by decide +kernel) (productOK [22, 41, 61] (by native_decide)) tab27
def r4_41 := single 41 36234
theorem r4_41_ok : RowCode 1485594 41 36234 2246508 r4_41 := leaf 41 36234 62 (by decide) (by decide) (by decide +kernel) (productOK [22, 27, 61] (by native_decide)) tab41
def r4_61 := single 61 24354
theorem r4_61_ok : RowCode 1485594 61 24354 1899612 r4_61 := leaf 61 24354 78 (by decide) (by decide) (by decide +kernel) (productOK [22, 27, 41] (by native_decide)) tab61
def r4_2501 := r4_41 ++ r4_61
theorem r4_2501_ok : RowCode 1485594 2501 594 4146120 r4_2501 := RowCode.join (a := 41) (b := 61) (d := 594) (by decide +kernel) r4_41_ok r4_61_ok (apartOK (by native_decide))
def r4_67527 := r4_27 ++ r4_2501
theorem r4_67527_ok : RowCode 1485594 67527 22 6567088 r4_67527 := RowCode.join (a := 27) (b := 2501) (d := 22) (by decide +kernel) r4_27_ok r4_2501_ok (apartOK (by native_decide))
def r4_1485594 := r4_22 ++ r4_67527
theorem r4_1485594_ok : RowCode 1485594 1485594 1 8998060 r4_1485594 := RowCode.join (a := 22) (b := 67527) (d := 1) (by decide +kernel) r4_22_ok r4_67527_ok (apartOK (by native_decide))
def b4_0 : List Nat := []
theorem b4_0_ok : ReserveCode 1485594 0 b4_0 := ReserveCode.zero
def s4_0 : List Nat := [2501, 7503, 20008, 30012, 32513, 42517, 50020, 52521, 57523, 65026, 72529, 180072, 302621, 305122, 392657, 395158, 697779, 787815]
def b4_1 := b4_0 ++ s4_0
theorem b4_1_ok : ReserveCode 1485594 1 b4_1 := addSpare 2501 22 27 s4_0 b4_0_ok (by decide) (by decide) (productOK [41, 61] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def s4_1 : List Nat := [2214, 3321, 13284, 15498, 17712, 19926, 27675, 33210, 70848, 89667, 90774, 92988, 96309, 99630, 161622, 210330, 238005, 399627, 448335, 637632, 847962]
def b4_2 := b4_1 ++ s4_1
theorem b4_2_ok : ReserveCode 1485594 2 b4_2 := addSpare 1107 22 61 s4_1 b4_1_ok (by decide) (by decide) (productOK [27, 41] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def s4_2 : List Nat := [4026, 6710, 12078, 14762, 18788, 25498, 26840, 32208, 41602, 44286, 48312, 52338, 56364, 100650, 150304, 209352, 407968, 460306, 617320, 868274]
def b4_3 := b4_2 ++ s4_2
theorem b4_3_ok : ReserveCode 1485594 3 b4_3 := addSpare 1342 27 41 s4_2 b4_2_ok (by decide) (by decide) (productOK [22, 61] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def sizes4 := 1485594 :: (r4_1485594 ++ b4_3)
theorem strip4 : StripCode 8000000 8800000 1485594 sizes4 :=
  ⟨8998060,3,r4_1485594,b4_3,r4_1485594_ok,b4_3_ok,by decide,by decide,by decide,by decide,
    (productOK [22, 27, 41, 61] (by native_decide)),(apartOK (by native_decide)),by native_decide,by native_decide,rfl⟩
def r5_29 := single 29 53280
theorem r5_29_ok : RowCode 1545120 29 53280 2344320 r5_29 := leaf 29 53280 44 (by decide) (by decide) (by decide +kernel) (productOK [32, 37, 45] (by native_decide)) tab29
def r5_32 := single 32 48285
theorem r5_32_ok : RowCode 1545120 32 48285 2027970 r5_32 := leaf 32 48285 42 (by decide) (by decide) (by decide +kernel) (productOK [29, 37, 45] (by native_decide)) tab32
def r5_37 := single 37 41760
theorem r5_37_ok : RowCode 1545120 37 41760 1962720 r5_37 := leaf 37 41760 47 (by decide) (by decide) (by decide +kernel) (productOK [29, 32, 45] (by native_decide)) tab37
def r5_45 := single 45 34336
theorem r5_45_ok : RowCode 1545120 45 34336 2746880 r5_45 := leaf 45 34336 80 (by decide) (by decide) (by decide +kernel) (productOK [29, 32, 37] (by native_decide)) tab45
def r5_1665 := r5_37 ++ r5_45
theorem r5_1665_ok : RowCode 1545120 1665 928 4709600 r5_1665 := RowCode.join (a := 37) (b := 45) (d := 928) (by decide +kernel) r5_37_ok r5_45_ok (apartOK (by native_decide))
def r5_53280 := r5_32 ++ r5_1665
theorem r5_53280_ok : RowCode 1545120 53280 29 6737570 r5_53280 := RowCode.join (a := 32) (b := 1665) (d := 29) (by decide +kernel) r5_32_ok r5_1665_ok (apartOK (by native_decide))
def r5_1545120 := r5_29 ++ r5_53280
theorem r5_1545120_ok : RowCode 1545120 1545120 1 9081890 r5_1545120 := RowCode.join (a := 29) (b := 53280) (d := 1) (by decide +kernel) r5_29_ok r5_53280_ok (apartOK (by native_decide))
def b5_0 : List Nat := []
theorem b5_0_ok : ReserveCode 1545120 0 b5_0 := ReserveCode.zero
def s5_0 : List Nat := [11655, 39960, 51615, 63270, 74925, 114885, 124875, 199800, 206460, 246420, 321345, 324675, 449550, 770895, 774225]
def b5_1 := b5_0 ++ s5_0
theorem b5_1_ok : ReserveCode 1545120 1 b5_1 := addSpare 1665 29 32 s5_0 b5_0_ok (by decide) (by decide) (productOK [37, 45] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def s5_1 : List Nat := [1440, 4320, 11520, 15840, 17280, 18720, 20160, 36000, 74880, 80640, 92160, 95040, 96480, 191520, 269280, 361440, 460800, 722880, 822240]
def b5_2 := b5_1 ++ s5_1
theorem b5_2_ok : ReserveCode 1545120 2 b5_2 := addSpare 1440 29 37 s5_1 b5_1_ok (by decide) (by decide) (productOK [32, 45] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def s5_2 : List Nat := [5920, 23680, 27232, 33152, 39072, 44992, 60384, 84064, 112480, 152736, 176416, 236800, 288896, 401376, 453472, 690272, 854848]
def b5_3 := b5_2 ++ s5_2
theorem b5_3_ok : ReserveCode 1545120 3 b5_3 := addSpare 1184 29 45 s5_2 b5_2_ok (by decide) (by decide) (productOK [32, 37] (by native_decide)) (by native_decide) (apartOK (by native_decide))
def sizes5 := 1545120 :: (r5_1545120 ++ b5_3)
theorem strip5 : StripCode 8000000 8800000 1545120 sizes5 :=
  ⟨9081890,3,r5_1545120,b5_3,r5_1545120_ok,b5_3_ok,by decide,by decide,by decide,by decide,
    (productOK [29, 32, 37, 45] (by native_decide)),(apartOK (by native_decide)),by native_decide,by native_decide,rfl⟩
def endSizes : List Nat := []
theorem endSizes_ok : WidthSum 8000000 8800000 0 endSizes := WidthSum.zero
def total5 := sizes5 ++ endSizes
theorem total5_ok : WidthSum 8000000 8800000 1545120 total5 := WidthSum.add strip5 endSizes_ok (apartOK (by native_decide))
def total4 := sizes4 ++ total5
theorem total4_ok : WidthSum 8000000 8800000 3030714 total4 := WidthSum.add strip4 total5_ok (apartOK (by native_decide))
def total3 := sizes3 ++ total4
theorem total3_ok : WidthSum 8000000 8800000 4029764 total3 := WidthSum.add strip3 total4_ok (apartOK (by native_decide))
def total2 := sizes2 ++ total3
theorem total2_ok : WidthSum 8000000 8800000 5404214 total2 := WidthSum.add strip2 total3_ok (apartOK (by native_decide))
def total1 := sizes1 ++ total2
theorem total1_ok : WidthSum 8000000 8800000 6896276 total1 := WidthSum.add strip1 total2_ok (apartOK (by native_decide))
def total0 := sizes0 ++ total1
theorem total0_ok : WidthSum 8000000 8800000 8000000 total0 := WidthSum.add strip0 total1_ok (apartOK (by native_decide))

theorem family (h : Nat) (lo : 8000000 ≤ h) (hi : h ≤ 8800000) :
    Tiled 8000000 h (Safe 0) :=
  (widthSound total0_ok lo hi).weaken (fun _ a => a.2)
theorem square8M : Square 8000000 :=
  (family 8000000 (by decide) (by decide)).weaken (fun _ _ => trivial)
#check family
#check square8M
#print axioms family
end Friedman.Test
