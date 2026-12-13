import BDC.RunWitnessData

/-! Precomputed integer numerators are certified against the defining rational
expressions, including the convolution. Filtering the tables to the 96 used
coordinates keeps independent kernel replay small. -/
namespace BDC.RunWitnessCache
open BDC.RunWitnessData
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def lowerTicks : List ℕ := [
    0, 59276270986, 103207484901, 120814135092, 108523771580, 82698966188, 59893353559, 46547373102,
    40850528935, 38421114831, 36032001215, 32536458394, 28248976686, 23996488210, 20447869709, 17854387624,
    16095675143, 14861851335, 13835272643, 12801995646, 11682063618, 10501875751, 9341671290, 8285298414,
    7387406807, 6661671281, 6085891674, 5616454921, 5204780129, 4810507813, 4408936432, 3992577947,
    3568229104, 3151578686, 2761286195, 2413963391, 2120840909, 1886307691, 1708080619, 1578526251,
    1486592628, 1419866577, 1366395524, 1316056135, 1261383573, 1197877828, 1123872096, 1040084498,
    948984206, 854093233, 759322826, 668414581, 584526493, 509976911, 446137615, 393452188,
    351547648, 319405192, 295558317, 278292008, 265823486, 256451946, 248670912, 241241923,
    233231915, 224019190, 213274232, 200922177, 187093698, 172070472, 156230540, 139997809,
    123798724, 108027992, 93024112, 79054516, 66309395, 54902735, 44878845, 36222569,
    28871494, 22728706, 17674964, 13579477, 10308838, 7733909, 5734697, 4203413,
    3046008, 2182495, 1546405, 1083664, 751138, 515050, 349409, 234544]

private def upperTicks : List ℕ := [
    0, 59276271030, 103207485051, 120814135356, 108523771895, 82698966489, 59893353820, 46547373339,
    40850529173, 38421115083, 36032001476, 32536458655, 28248976932, 23996488438, 20447869917, 17854387819,
    16095675330, 14861851519, 13835272825, 12801995824, 11682063788, 10501875912, 9341671440, 8285298554,
    7387406936, 6661671403, 6085891790, 5616455032, 5204780236, 4810507916, 4408936530, 3992578039,
    3568229188, 3151578763, 2761286265, 2413963454, 2120840966, 1886307744, 1708080668, 1578526298,
    1486592673, 1419866621, 1366395568, 1316056178, 1261383615, 1197877869, 1123872135, 1040084536,
    948984241, 854093265, 759322855, 668414607, 584526517, 509976932, 446137635, 393452205,
    351547664, 319405207, 295558332, 278292022, 265823500, 256451959, 248670926, 241241936,
    233231928, 224019203, 213274244, 200922189, 187093710, 172070482, 156230550, 139997818,
    123798733, 108028000, 93024119, 79054522, 66309401, 54902740, 44878850, 36222573,
    28871497, 22728710, 17674967, 13579480, 10308840, 7733911, 5734699, 4203416,
    3046011, 2182497, 1546407, 1083666, 751140, 515052, 349411, 234546]

private def pairLowerTicks : List ℕ := [
    0, 0, 3513676302005705412196, 12235509685550358764772, 24974607760895351061225, 37803615031867619247544, 46801158931556750518360, 50393225120718762703844,
    49641011313542253297454, 46872543508313945684560, 44073067019530580956154, 42082251050706280611986, 40731011818506783172735, 39442908346676135201896, 37773023084261803080378, 35630018003028539492470,
    33210217739788484478809, 30805951564852624874758, 28638412681485433152457, 26785705820099034123236, 25200945841466773184117, 23776642371209981193988, 22409841658338221195548, 21041090835627029865830,
    19661969041492229901606, 18300383119920047522968, 16997545840262540979236, 15788050869369671920276, 14688852752563348404411, 13697640783875550523912, 12797806326680161833632, 11966184897149158673176,
    11180362915209572033497, 10423678362461725371306, 9687384685771830225961, 8970387148932394386810, 8277404398262446645955, 7616451635538192269644, 6996353406285358906394, 6424727622776948891498,
    5906638706076880067328, 5443940741173891239292, 5035224995829477021963, 4676234015395012825534, 4360587101685278329376, 4080664540212376525268, 3828512452720152462910, 3596653391231831974432,
    3378718196567024282391, 3169849997672256281378, 2966867823632422792203, 2768210496470128233978, 2573706890072063394298, 2384233395724374125378, 2201322796636193067161, 2026782156306759912286,
    1862363760976479441641, 1709516285806120497566, 1569226634657030237423, 1441948925873663417526, 1327607307291413406372, 1225654004057312135536, 1135162692967801677451, 1054938916879044588228,
    983632626097930888226, 919841990743021260534, 862201586021394355538, 809451429062445562424, 760485940411299168415, 714383720390181231334, 670420180177800979563, 628065709928339884814,
    586972354236473063717, 546952012196575069672, 507949070098419538811, 470010153849445552992, 433253382839088056763, 397839136116182713138, 363943917347895446631, 331738451722482452372,
    301370687005041842726, 272953930991224055712, 246559965321111700737, 222216654262789763714, 199909329175070095746, 179585087415759430816, 161159091078470814615, 144521979349205942004,
    129547601653892925237, 116100418904031243064, 104042083330791534562, 93236879606896820836, 83555871094388894804, 74879734136221925286, 67100373866212231816, 60121492599401058136]

private def pairUpperTicks : List ℕ := [
    0, 0, 3513676307222017260900, 12235509712415498745060, 24974607833787111545961, 37803615169499554530012, 46801159135886285157366, 50393225377285643820318,
    49641011602342827689173, 46872543815129185800108, 44073067340178713788915, 42082251387428597100972, 40731012174051093400560, 39442908719596278825366, 37773023468956505333559, 35630018391873730354672,
    33210218126443213778243, 30805951945901540455404, 28638413056537493677877, 26785706190456076564096, 25200946208446807157422, 23776642734892466335184, 22409842017530242978877, 21041091188257941106682,
    19661969385480015646260, 18300383453498856295546, 16997546162578867064414, 15788051180371135085212, 14688853052729669330799, 13697641073908439469662, 12797806607202855388375, 11966185168466500436942,
    11180363177229141859310, 10423678614614621731150, 9687384927378826902895, 8970387379404979213646, 8277404617197276718255, 7616451842795918614706, 6996353602115216997670, 6424727807648651008782,
    5906638880741110544494, 5443940906467866700712, 5035225152659204349766, 4676234164742607609930, 4360587244402607337120, 4080664676977275584764, 3828512584039803750906, 3596653517380526220230,
    3378718317788214059938, 3169850113987254240844, 2966867934911210913667, 2768210602500956705544, 2573706990649359026300, 2384233490815575370476, 2201322886233516873492, 2026782240621623646250,
    1862363840114970374092, 1709516359986084952578, 1569226704164388769228, 1441948991155509871574, 1327607368750518861996, 1225654062110577138560, 1135162747886091279183, 1054938969050788820000,
    983632675773233782184, 919842038163169051420, 862201631405867220361, 809451472506670417486, 760485982031448404271, 714383760333031241120, 670420218384999961822, 628065746404590114798,
    586972388947696907650, 546952045225866889712, 507949101490937491558, 470010183594510065420, 433253410871776921218, 397839162472999410092, 363943942049683844116, 331738474881066606996,
    301370708661096185185, 272953951115371139600, 246559984070283051393, 222216671724839611152, 199909345473067767352, 179585102549543972378, 161159105077205281044, 144521992288547623196,
    129547613773859190977, 116100430424328800786, 104042094279866770765, 93236889955344628060, 83555880816289094339, 74879743259605195460, 67100382460228225604, 60121500740260515648]

def lower (k : ℕ) : ℚ := ((lowerTicks.getD k 0:ℕ):ℚ)/grid
def upper (k : ℕ) : ℚ := ((upperTicks.getD k 0:ℕ):ℚ)/grid
def pairLower (k : ℕ) : ℚ := ((pairLowerTicks.getD k 0:ℕ):ℚ)/(grid:ℚ)^2
def pairUpper (k : ℕ) : ℚ := ((pairUpperTicks.getD k 0:ℕ):ℚ)/(grid:ℚ)^2

theorem qsum_congr {n : ℕ} (f g : ℕ → ℚ) (eq : ∀ k, k<n → f k=g k) :
    qsum n f=qsum n g := by
  simp only [qsum_eq]
  exact Finset.sum_congr rfl fun k hk => eq k (Finset.mem_range.mp hk)
private theorem positive_eq_0 : ∀ k : Fin 8, psLo (k.val+0) = lower (k.val+0) ∧ psHi (k.val+0) = upper (k.val+0) := by decide +kernel
private theorem positive_eq_1 : ∀ k : Fin 8, psLo (k.val+8) = lower (k.val+8) ∧ psHi (k.val+8) = upper (k.val+8) := by decide +kernel
private theorem positive_eq_2 : ∀ k : Fin 8, psLo (k.val+16) = lower (k.val+16) ∧ psHi (k.val+16) = upper (k.val+16) := by decide +kernel
private theorem positive_eq_3 : ∀ k : Fin 8, psLo (k.val+24) = lower (k.val+24) ∧ psHi (k.val+24) = upper (k.val+24) := by decide +kernel
private theorem positive_eq_4 : ∀ k : Fin 8, psLo (k.val+32) = lower (k.val+32) ∧ psHi (k.val+32) = upper (k.val+32) := by decide +kernel
private theorem positive_eq_5 : ∀ k : Fin 8, psLo (k.val+40) = lower (k.val+40) ∧ psHi (k.val+40) = upper (k.val+40) := by decide +kernel
private theorem positive_eq_6 : ∀ k : Fin 8, psLo (k.val+48) = lower (k.val+48) ∧ psHi (k.val+48) = upper (k.val+48) := by decide +kernel
private theorem positive_eq_7 : ∀ k : Fin 8, psLo (k.val+56) = lower (k.val+56) ∧ psHi (k.val+56) = upper (k.val+56) := by decide +kernel
private theorem positive_eq_8 : ∀ k : Fin 8, psLo (k.val+64) = lower (k.val+64) ∧ psHi (k.val+64) = upper (k.val+64) := by decide +kernel
private theorem positive_eq_9 : ∀ k : Fin 8, psLo (k.val+72) = lower (k.val+72) ∧ psHi (k.val+72) = upper (k.val+72) := by decide +kernel
private theorem positive_eq_10 : ∀ k : Fin 8, psLo (k.val+80) = lower (k.val+80) ∧ psHi (k.val+80) = upper (k.val+80) := by decide +kernel
private theorem positive_eq_11 : ∀ k : Fin 8, psLo (k.val+88) = lower (k.val+88) ∧ psHi (k.val+88) = upper (k.val+88) := by decide +kernel

theorem positive_eq (k : ℕ) (hk : k<cutoff) : psLo k = lower k ∧ psHi k = upper k := by
  change k<96 at hk
  by_cases h : k<8
  · let a : Fin 8 := ⟨k-0,by omega⟩
    simpa only [a,show k-0+0=k by omega] using positive_eq_0 a
  by_cases h : k<16
  · let a : Fin 8 := ⟨k-8,by omega⟩
    simpa only [a,show k-8+8=k by omega] using positive_eq_1 a
  by_cases h : k<24
  · let a : Fin 8 := ⟨k-16,by omega⟩
    simpa only [a,show k-16+16=k by omega] using positive_eq_2 a
  by_cases h : k<32
  · let a : Fin 8 := ⟨k-24,by omega⟩
    simpa only [a,show k-24+24=k by omega] using positive_eq_3 a
  by_cases h : k<40
  · let a : Fin 8 := ⟨k-32,by omega⟩
    simpa only [a,show k-32+32=k by omega] using positive_eq_4 a
  by_cases h : k<48
  · let a : Fin 8 := ⟨k-40,by omega⟩
    simpa only [a,show k-40+40=k by omega] using positive_eq_5 a
  by_cases h : k<56
  · let a : Fin 8 := ⟨k-48,by omega⟩
    simpa only [a,show k-48+48=k by omega] using positive_eq_6 a
  by_cases h : k<64
  · let a : Fin 8 := ⟨k-56,by omega⟩
    simpa only [a,show k-56+56=k by omega] using positive_eq_7 a
  by_cases h : k<72
  · let a : Fin 8 := ⟨k-64,by omega⟩
    simpa only [a,show k-64+64=k by omega] using positive_eq_8 a
  by_cases h : k<80
  · let a : Fin 8 := ⟨k-72,by omega⟩
    simpa only [a,show k-72+72=k by omega] using positive_eq_9 a
  by_cases h : k<88
  · let a : Fin 8 := ⟨k-80,by omega⟩
    simpa only [a,show k-80+80=k by omega] using positive_eq_10 a
  let a : Fin 8 := ⟨k-88,by omega⟩
  simpa only [a,show k-88+88=k by omega] using positive_eq_11 a

private theorem pair_cert_0 : ∀ k : Fin 8, qsum ((k.val+0)+1) (fun j => lower j*lower ((k.val+0)-j))=pairLower (k.val+0) ∧
      qsum ((k.val+0)+1) (fun j => upper j*upper ((k.val+0)-j))=pairUpper (k.val+0) := by decide +kernel
private theorem pair_cert_1 : ∀ k : Fin 8, qsum ((k.val+8)+1) (fun j => lower j*lower ((k.val+8)-j))=pairLower (k.val+8) ∧
      qsum ((k.val+8)+1) (fun j => upper j*upper ((k.val+8)-j))=pairUpper (k.val+8) := by decide +kernel
private theorem pair_cert_2 : ∀ k : Fin 8, qsum ((k.val+16)+1) (fun j => lower j*lower ((k.val+16)-j))=pairLower (k.val+16) ∧
      qsum ((k.val+16)+1) (fun j => upper j*upper ((k.val+16)-j))=pairUpper (k.val+16) := by decide +kernel
private theorem pair_cert_3 : ∀ k : Fin 8, qsum ((k.val+24)+1) (fun j => lower j*lower ((k.val+24)-j))=pairLower (k.val+24) ∧
      qsum ((k.val+24)+1) (fun j => upper j*upper ((k.val+24)-j))=pairUpper (k.val+24) := by decide +kernel
private theorem pair_cert_4 : ∀ k : Fin 8, qsum ((k.val+32)+1) (fun j => lower j*lower ((k.val+32)-j))=pairLower (k.val+32) ∧
      qsum ((k.val+32)+1) (fun j => upper j*upper ((k.val+32)-j))=pairUpper (k.val+32) := by decide +kernel
private theorem pair_cert_5 : ∀ k : Fin 8, qsum ((k.val+40)+1) (fun j => lower j*lower ((k.val+40)-j))=pairLower (k.val+40) ∧
      qsum ((k.val+40)+1) (fun j => upper j*upper ((k.val+40)-j))=pairUpper (k.val+40) := by decide +kernel
private theorem pair_cert_6 : ∀ k : Fin 8, qsum ((k.val+48)+1) (fun j => lower j*lower ((k.val+48)-j))=pairLower (k.val+48) ∧
      qsum ((k.val+48)+1) (fun j => upper j*upper ((k.val+48)-j))=pairUpper (k.val+48) := by decide +kernel
private theorem pair_cert_7 : ∀ k : Fin 8, qsum ((k.val+56)+1) (fun j => lower j*lower ((k.val+56)-j))=pairLower (k.val+56) ∧
      qsum ((k.val+56)+1) (fun j => upper j*upper ((k.val+56)-j))=pairUpper (k.val+56) := by decide +kernel
private theorem pair_cert_8 : ∀ k : Fin 8, qsum ((k.val+64)+1) (fun j => lower j*lower ((k.val+64)-j))=pairLower (k.val+64) ∧
      qsum ((k.val+64)+1) (fun j => upper j*upper ((k.val+64)-j))=pairUpper (k.val+64) := by decide +kernel
private theorem pair_cert_9 : ∀ k : Fin 8, qsum ((k.val+72)+1) (fun j => lower j*lower ((k.val+72)-j))=pairLower (k.val+72) ∧
      qsum ((k.val+72)+1) (fun j => upper j*upper ((k.val+72)-j))=pairUpper (k.val+72) := by decide +kernel
private theorem pair_cert_10 : ∀ k : Fin 8, qsum ((k.val+80)+1) (fun j => lower j*lower ((k.val+80)-j))=pairLower (k.val+80) ∧
      qsum ((k.val+80)+1) (fun j => upper j*upper ((k.val+80)-j))=pairUpper (k.val+80) := by decide +kernel
private theorem pair_cert_11 : ∀ k : Fin 8, qsum ((k.val+88)+1) (fun j => lower j*lower ((k.val+88)-j))=pairLower (k.val+88) ∧
      qsum ((k.val+88)+1) (fun j => upper j*upper ((k.val+88)-j))=pairUpper (k.val+88) := by decide +kernel

theorem pair_cert (k : ℕ) (hk : k<cutoff) : qsum (k+1) (fun j => lower j*lower (k-j))=pairLower k ∧
      qsum (k+1) (fun j => upper j*upper (k-j))=pairUpper k := by
  change k<96 at hk
  by_cases h : k<8
  · let a : Fin 8 := ⟨k-0,by omega⟩
    simpa only [a,show k-0+0=k by omega] using pair_cert_0 a
  by_cases h : k<16
  · let a : Fin 8 := ⟨k-8,by omega⟩
    simpa only [a,show k-8+8=k by omega] using pair_cert_1 a
  by_cases h : k<24
  · let a : Fin 8 := ⟨k-16,by omega⟩
    simpa only [a,show k-16+16=k by omega] using pair_cert_2 a
  by_cases h : k<32
  · let a : Fin 8 := ⟨k-24,by omega⟩
    simpa only [a,show k-24+24=k by omega] using pair_cert_3 a
  by_cases h : k<40
  · let a : Fin 8 := ⟨k-32,by omega⟩
    simpa only [a,show k-32+32=k by omega] using pair_cert_4 a
  by_cases h : k<48
  · let a : Fin 8 := ⟨k-40,by omega⟩
    simpa only [a,show k-40+40=k by omega] using pair_cert_5 a
  by_cases h : k<56
  · let a : Fin 8 := ⟨k-48,by omega⟩
    simpa only [a,show k-48+48=k by omega] using pair_cert_6 a
  by_cases h : k<64
  · let a : Fin 8 := ⟨k-56,by omega⟩
    simpa only [a,show k-56+56=k by omega] using pair_cert_7 a
  by_cases h : k<72
  · let a : Fin 8 := ⟨k-64,by omega⟩
    simpa only [a,show k-64+64=k by omega] using pair_cert_8 a
  by_cases h : k<80
  · let a : Fin 8 := ⟨k-72,by omega⟩
    simpa only [a,show k-72+72=k by omega] using pair_cert_9 a
  by_cases h : k<88
  · let a : Fin 8 := ⟨k-80,by omega⟩
    simpa only [a,show k-80+80=k by omega] using pair_cert_10 a
  let a : Fin 8 := ⟨k-88,by omega⟩
  simpa only [a,show k-88+88=k by omega] using pair_cert_11 a

private theorem small_0 : ∀ k : Fin 8, upper (k.val+0)≤1 ∧ pairUpper (k.val+0)≤1 ∧ ∀ i, poissonHi i (k.val+0)≤1 := by decide +kernel
private theorem small_1 : ∀ k : Fin 8, upper (k.val+8)≤1 ∧ pairUpper (k.val+8)≤1 ∧ ∀ i, poissonHi i (k.val+8)≤1 := by decide +kernel
private theorem small_2 : ∀ k : Fin 8, upper (k.val+16)≤1 ∧ pairUpper (k.val+16)≤1 ∧ ∀ i, poissonHi i (k.val+16)≤1 := by decide +kernel
private theorem small_3 : ∀ k : Fin 8, upper (k.val+24)≤1 ∧ pairUpper (k.val+24)≤1 ∧ ∀ i, poissonHi i (k.val+24)≤1 := by decide +kernel
private theorem small_4 : ∀ k : Fin 8, upper (k.val+32)≤1 ∧ pairUpper (k.val+32)≤1 ∧ ∀ i, poissonHi i (k.val+32)≤1 := by decide +kernel
private theorem small_5 : ∀ k : Fin 8, upper (k.val+40)≤1 ∧ pairUpper (k.val+40)≤1 ∧ ∀ i, poissonHi i (k.val+40)≤1 := by decide +kernel
private theorem small_6 : ∀ k : Fin 8, upper (k.val+48)≤1 ∧ pairUpper (k.val+48)≤1 ∧ ∀ i, poissonHi i (k.val+48)≤1 := by decide +kernel
private theorem small_7 : ∀ k : Fin 8, upper (k.val+56)≤1 ∧ pairUpper (k.val+56)≤1 ∧ ∀ i, poissonHi i (k.val+56)≤1 := by decide +kernel
private theorem small_8 : ∀ k : Fin 8, upper (k.val+64)≤1 ∧ pairUpper (k.val+64)≤1 ∧ ∀ i, poissonHi i (k.val+64)≤1 := by decide +kernel
private theorem small_9 : ∀ k : Fin 8, upper (k.val+72)≤1 ∧ pairUpper (k.val+72)≤1 ∧ ∀ i, poissonHi i (k.val+72)≤1 := by decide +kernel
private theorem small_10 : ∀ k : Fin 8, upper (k.val+80)≤1 ∧ pairUpper (k.val+80)≤1 ∧ ∀ i, poissonHi i (k.val+80)≤1 := by decide +kernel
private theorem small_11 : ∀ k : Fin 8, upper (k.val+88)≤1 ∧ pairUpper (k.val+88)≤1 ∧ ∀ i, poissonHi i (k.val+88)≤1 := by decide +kernel

theorem small (k : ℕ) (hk : k<cutoff) : upper k≤1 ∧ pairUpper k≤1 ∧ ∀ i, poissonHi i k≤1 := by
  change k<96 at hk
  by_cases h : k<8
  · let a : Fin 8 := ⟨k-0,by omega⟩
    simpa only [a,show k-0+0=k by omega] using small_0 a
  by_cases h : k<16
  · let a : Fin 8 := ⟨k-8,by omega⟩
    simpa only [a,show k-8+8=k by omega] using small_1 a
  by_cases h : k<24
  · let a : Fin 8 := ⟨k-16,by omega⟩
    simpa only [a,show k-16+16=k by omega] using small_2 a
  by_cases h : k<32
  · let a : Fin 8 := ⟨k-24,by omega⟩
    simpa only [a,show k-24+24=k by omega] using small_3 a
  by_cases h : k<40
  · let a : Fin 8 := ⟨k-32,by omega⟩
    simpa only [a,show k-32+32=k by omega] using small_4 a
  by_cases h : k<48
  · let a : Fin 8 := ⟨k-40,by omega⟩
    simpa only [a,show k-40+40=k by omega] using small_5 a
  by_cases h : k<56
  · let a : Fin 8 := ⟨k-48,by omega⟩
    simpa only [a,show k-48+48=k by omega] using small_6 a
  by_cases h : k<64
  · let a : Fin 8 := ⟨k-56,by omega⟩
    simpa only [a,show k-56+56=k by omega] using small_7 a
  by_cases h : k<72
  · let a : Fin 8 := ⟨k-64,by omega⟩
    simpa only [a,show k-64+64=k by omega] using small_8 a
  by_cases h : k<80
  · let a : Fin 8 := ⟨k-72,by omega⟩
    simpa only [a,show k-72+72=k by omega] using small_9 a
  by_cases h : k<88
  · let a : Fin 8 := ⟨k-80,by omega⟩
    simpa only [a,show k-80+80=k by omega] using small_10 a
  let a : Fin 8 := ⟨k-88,by omega⟩
  simpa only [a,show k-88+88=k by omega] using small_11 a

theorem pair_eq (k : ℕ) (h : k<cutoff) : sumLo k=pairLower k ∧ sumHi k=pairUpper k := by
  have eq (j : ℕ) (hj : j<k+1) := positive_eq j (by omega : j<cutoff)
  have rev (j : ℕ) := positive_eq (k-j) (by omega : k-j<cutoff)
  constructor
  · exact (qsum_congr _ _ fun j hj => congrArg₂ (·*·) (eq j hj).1 (rev j).1).trans (pair_cert k h).1
  · exact (qsum_congr _ _ fun j hj => congrArg₂ (·*·) (eq j hj).2 (rev j).2).trans (pair_cert k h).2
end BDC.RunWitnessCache
