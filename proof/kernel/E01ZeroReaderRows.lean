import E01ReaderFamilies
namespace SquareHex.MixedMoves.Marked.NativeWalls.E01.ZeroReaderRows
open Set Census.Geometry PairSearch Canonical ReaderFamilies
open Canonical.ConvexRegions.EndpointMarks Canonical.ConvexRegions.EndpointMarks.LongArchive.ShapeCount
set_option maxHeartbeats 0
set_option maxRecDepth 65536
noncomputable section
abbrev refTable := (presentations 0).table
private def reference : Reader refTable M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,8,20,21,6,16,12,10,15,5,17,13,11,14,4,1,18,7,19,9,3,3,9,19,7,18,1,4,14,11,13,17,5,15,10,12,16,6,21,20,8,2,0])[i.val]!) : Fin 44 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
private theorem canonical_valid : Valid true M0.table := by decide +kernel
private theorem ref_family : groupFamily refTable 0 (presentations 0).valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  unfold groupFamily bodyFamily
  congr 1
  funext x
  change groupedBody (fun _ : Fin 44=>false) x = flat ⁻¹' (flat '' groupedBody (erased refTable 0) x)
  rw [flat_inj.preimage_image]
  have z : erased refTable 0 = fun _=>false := by funext a; simp [erased]
  rw [z]
namespace H00R000
def T : Table (Fin 22) := ⟨(fun i=>(#[0,0,0,3,3,0,2,1,1,2,0,2,1,1,2,0,0,3,0,3,0,0])[i.val]!),(fun i=>(#[![0,0,0,1],![1,1,2,0],![2,5,1,3],![3,6,4,2],![4,11,3,4],![5,2,5,6],![6,3,7,5],![7,12,6,8],![8,13,9,7],![9,17,8,10],![10,18,10,9],![11,4,12,11],![12,7,11,13],![13,8,14,12],![14,19,13,15],![15,20,16,14],![16,16,15,16],![17,9,19,18],![18,10,21,17],![19,14,17,20],![20,15,20,19],![21,21,18,21]])[i.val]!)⟩
private def reading : Reader T M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,8,20,21,6,16,12,10,15,5,17,13,11,14,4,1,18,7,19,9,3])[i.val]!) : Fin 22 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
theorem valid : Valid true T := valid_of_reader reading canonical_valid (by decide +kernel)
theorem physical_family : groupFamily T 0 valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  obtain ⟨ps,cert⟩ := short_of_readers reading reference (s:=0) (u:=0) (by decide +kernel)
  exact (rooted_short_same_family _ _ cert).trans ref_family
end H00R000
namespace H02R000
def T : Table (Fin 44) := ⟨(fun i=>(#[0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,3,0,3,0,0])[i.val]!),(fun i=>(#[![0,2,2,1],![1,3,4,0],![2,0,0,3],![3,1,6,2],![4,10,1,5],![5,11,8,4],![6,12,3,7],![7,13,9,6],![8,22,5,9],![9,23,7,8],![10,4,12,11],![11,5,14,10],![12,6,10,13],![13,7,16,12],![14,24,11,15],![15,25,18,14],![16,26,13,17],![17,27,20,16],![18,34,15,19],![19,35,21,18],![20,39,17,21],![21,40,19,20],![22,8,24,23],![23,9,26,22],![24,14,22,25],![25,15,28,24],![26,16,23,27],![27,17,30,26],![28,36,25,29],![29,37,32,28],![30,41,27,31],![31,42,33,30],![32,32,29,33],![33,33,31,32],![34,18,36,35],![35,19,38,34],![36,28,34,37],![37,29,37,36],![38,43,35,38],![39,20,41,40],![40,21,43,39],![41,30,39,42],![42,31,42,41],![43,38,40,43]])[i.val]!)⟩
private def reading : Reader T M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,0,2,8,20,8,20,21,21,6,16,6,16,12,10,12,10,15,5,15,5,17,17,13,11,13,11,14,4,14,4,1,1,18,7,19,9,3,18,7,19,9,3])[i.val]!) : Fin 44 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
theorem valid : Valid true T := valid_of_reader reading canonical_valid (by decide +kernel)
theorem physical_family : groupFamily T 0 valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  obtain ⟨ps,cert⟩ := short_of_readers reading reference (s:=0) (u:=0) (by decide +kernel)
  exact (rooted_short_same_family _ _ cert).trans ref_family
end H02R000
namespace H02R001
def T : Table (Fin 44) := ⟨(fun i=>(#[0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,3,0,3,0,0])[i.val]!),(fun i=>(#[![0,2,2,1],![1,3,4,0],![2,0,0,3],![3,1,6,2],![4,10,1,5],![5,11,8,4],![6,12,3,7],![7,13,9,6],![8,22,5,9],![9,23,7,8],![10,4,12,11],![11,5,14,10],![12,6,10,13],![13,7,16,12],![14,24,11,15],![15,25,18,14],![16,26,13,17],![17,27,20,16],![18,34,15,19],![19,35,21,18],![20,39,17,21],![21,40,19,20],![22,8,24,23],![23,9,26,22],![24,14,22,25],![25,15,28,24],![26,16,23,27],![27,17,30,26],![28,36,25,29],![29,37,32,28],![30,41,27,31],![31,42,33,30],![32,32,29,33],![33,33,31,32],![39,18,36,35],![40,19,38,34],![41,28,34,37],![42,29,37,36],![43,43,35,38],![34,20,41,40],![35,21,43,39],![36,30,39,42],![37,31,42,41],![38,38,40,43]])[i.val]!)⟩
private def reading : Reader T M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,0,2,8,20,8,20,21,21,6,16,6,16,12,10,12,10,15,5,15,5,17,17,13,11,13,11,14,4,14,4,1,1,18,7,19,9,3,18,7,19,9,3])[i.val]!) : Fin 44 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
theorem valid : Valid true T := valid_of_reader reading canonical_valid (by decide +kernel)
theorem physical_family : groupFamily T 0 valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  obtain ⟨ps,cert⟩ := short_of_readers reading reference (s:=0) (u:=0) (by decide +kernel)
  exact (rooted_short_same_family _ _ cert).trans ref_family
end H02R001
namespace H02R002
def T : Table (Fin 44) := ⟨(fun i=>(#[0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,3,0,3,0,0])[i.val]!),(fun i=>(#[![0,2,2,1],![1,3,4,0],![2,0,0,3],![3,1,6,2],![4,10,1,5],![5,11,8,4],![6,12,3,7],![7,13,9,6],![8,22,5,9],![9,23,7,8],![12,4,12,11],![13,5,14,10],![10,6,10,13],![11,7,16,12],![16,24,11,15],![17,25,18,14],![14,26,13,17],![15,27,20,16],![20,34,15,19],![21,35,21,18],![18,39,17,21],![19,40,19,20],![23,8,24,23],![22,9,26,22],![26,14,22,25],![27,15,28,24],![24,16,23,27],![25,17,30,26],![30,36,25,29],![31,37,32,28],![28,41,27,31],![29,42,33,30],![33,32,29,33],![32,33,31,32],![34,18,36,35],![35,19,38,34],![36,28,34,37],![37,29,37,36],![38,43,35,38],![39,20,41,40],![40,21,43,39],![41,30,39,42],![42,31,42,41],![43,38,40,43]])[i.val]!)⟩
private def reading : Reader T M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,0,2,8,20,8,20,21,21,6,16,6,16,12,10,12,10,15,5,15,5,17,17,13,11,13,11,14,4,14,4,1,1,18,7,19,9,3,18,7,19,9,3])[i.val]!) : Fin 44 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
theorem valid : Valid true T := valid_of_reader reading canonical_valid (by decide +kernel)
theorem physical_family : groupFamily T 0 valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  obtain ⟨ps,cert⟩ := short_of_readers reading reference (s:=0) (u:=0) (by decide +kernel)
  exact (rooted_short_same_family _ _ cert).trans ref_family
end H02R002
namespace H02R003
def T : Table (Fin 44) := ⟨(fun i=>(#[0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,3,0,3,0,0])[i.val]!),(fun i=>(#[![0,2,2,1],![1,3,4,0],![2,0,0,3],![3,1,6,2],![4,10,1,5],![5,11,8,4],![6,12,3,7],![7,13,9,6],![8,22,5,9],![9,23,7,8],![12,4,12,11],![13,5,14,10],![10,6,10,13],![11,7,16,12],![16,24,11,15],![17,25,18,14],![14,26,13,17],![15,27,20,16],![20,34,15,19],![21,35,21,18],![18,39,17,21],![19,40,19,20],![23,8,24,23],![22,9,26,22],![26,14,22,25],![27,15,28,24],![24,16,23,27],![25,17,30,26],![30,36,25,29],![31,37,32,28],![28,41,27,31],![29,42,33,30],![33,32,29,33],![32,33,31,32],![39,18,36,35],![40,19,38,34],![41,28,34,37],![42,29,37,36],![43,43,35,38],![34,20,41,40],![35,21,43,39],![36,30,39,42],![37,31,42,41],![38,38,40,43]])[i.val]!)⟩
private def reading : Reader T M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,0,2,8,20,8,20,21,21,6,16,6,16,12,10,12,10,15,5,15,5,17,17,13,11,13,11,14,4,14,4,1,1,18,7,19,9,3,18,7,19,9,3])[i.val]!) : Fin 44 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
theorem valid : Valid true T := valid_of_reader reading canonical_valid (by decide +kernel)
theorem physical_family : groupFamily T 0 valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  obtain ⟨ps,cert⟩ := short_of_readers reading reference (s:=0) (u:=0) (by decide +kernel)
  exact (rooted_short_same_family _ _ cert).trans ref_family
end H02R003
namespace H02R004
def T : Table (Fin 44) := ⟨(fun i=>(#[0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,3,0,3,0,0])[i.val]!),(fun i=>(#[![2,2,2,1],![3,3,4,0],![0,0,0,3],![1,1,6,2],![6,10,1,5],![7,11,8,4],![4,12,3,7],![5,13,9,6],![9,22,5,9],![8,23,7,8],![10,4,12,11],![11,5,14,10],![12,6,10,13],![13,7,16,12],![14,24,11,15],![15,25,18,14],![16,26,13,17],![17,27,20,16],![18,34,15,19],![19,35,21,18],![20,39,17,21],![21,40,19,20],![22,8,24,23],![23,9,26,22],![24,14,22,25],![25,15,28,24],![26,16,23,27],![27,17,30,26],![28,36,25,29],![29,37,32,28],![30,41,27,31],![31,42,33,30],![32,32,29,33],![33,33,31,32],![34,18,36,35],![35,19,38,34],![36,28,34,37],![37,29,37,36],![38,43,35,38],![39,20,41,40],![40,21,43,39],![41,30,39,42],![42,31,42,41],![43,38,40,43]])[i.val]!)⟩
private def reading : Reader T M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,0,2,8,20,8,20,21,21,6,16,6,16,12,10,12,10,15,5,15,5,17,17,13,11,13,11,14,4,14,4,1,1,18,7,19,9,3,18,7,19,9,3])[i.val]!) : Fin 44 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
theorem valid : Valid true T := valid_of_reader reading canonical_valid (by decide +kernel)
theorem physical_family : groupFamily T 0 valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  obtain ⟨ps,cert⟩ := short_of_readers reading reference (s:=0) (u:=0) (by decide +kernel)
  exact (rooted_short_same_family _ _ cert).trans ref_family
end H02R004
namespace H02R005
def T : Table (Fin 44) := ⟨(fun i=>(#[0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,3,0,3,0,0])[i.val]!),(fun i=>(#[![2,2,2,1],![3,3,4,0],![0,0,0,3],![1,1,6,2],![6,10,1,5],![7,11,8,4],![4,12,3,7],![5,13,9,6],![9,22,5,9],![8,23,7,8],![10,4,12,11],![11,5,14,10],![12,6,10,13],![13,7,16,12],![14,24,11,15],![15,25,18,14],![16,26,13,17],![17,27,20,16],![18,34,15,19],![19,35,21,18],![20,39,17,21],![21,40,19,20],![22,8,24,23],![23,9,26,22],![24,14,22,25],![25,15,28,24],![26,16,23,27],![27,17,30,26],![28,36,25,29],![29,37,32,28],![30,41,27,31],![31,42,33,30],![32,32,29,33],![33,33,31,32],![39,18,36,35],![40,19,38,34],![41,28,34,37],![42,29,37,36],![43,43,35,38],![34,20,41,40],![35,21,43,39],![36,30,39,42],![37,31,42,41],![38,38,40,43]])[i.val]!)⟩
private def reading : Reader T M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,0,2,8,20,8,20,21,21,6,16,6,16,12,10,12,10,15,5,15,5,17,17,13,11,13,11,14,4,14,4,1,1,18,7,19,9,3,18,7,19,9,3])[i.val]!) : Fin 44 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
theorem valid : Valid true T := valid_of_reader reading canonical_valid (by decide +kernel)
theorem physical_family : groupFamily T 0 valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  obtain ⟨ps,cert⟩ := short_of_readers reading reference (s:=0) (u:=0) (by decide +kernel)
  exact (rooted_short_same_family _ _ cert).trans ref_family
end H02R005
namespace H02R006
def T : Table (Fin 44) := ⟨(fun i=>(#[0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,3,0,3,0,0])[i.val]!),(fun i=>(#[![2,2,2,1],![3,3,4,0],![0,0,0,3],![1,1,6,2],![6,10,1,5],![7,11,8,4],![4,12,3,7],![5,13,9,6],![9,22,5,9],![8,23,7,8],![12,4,12,11],![13,5,14,10],![10,6,10,13],![11,7,16,12],![16,24,11,15],![17,25,18,14],![14,26,13,17],![15,27,20,16],![20,34,15,19],![21,35,21,18],![18,39,17,21],![19,40,19,20],![23,8,24,23],![22,9,26,22],![26,14,22,25],![27,15,28,24],![24,16,23,27],![25,17,30,26],![30,36,25,29],![31,37,32,28],![28,41,27,31],![29,42,33,30],![33,32,29,33],![32,33,31,32],![34,18,36,35],![35,19,38,34],![36,28,34,37],![37,29,37,36],![38,43,35,38],![39,20,41,40],![40,21,43,39],![41,30,39,42],![42,31,42,41],![43,38,40,43]])[i.val]!)⟩
private def reading : Reader T M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,0,2,8,20,8,20,21,21,6,16,6,16,12,10,12,10,15,5,15,5,17,17,13,11,13,11,14,4,14,4,1,1,18,7,19,9,3,18,7,19,9,3])[i.val]!) : Fin 44 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
theorem valid : Valid true T := valid_of_reader reading canonical_valid (by decide +kernel)
theorem physical_family : groupFamily T 0 valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  obtain ⟨ps,cert⟩ := short_of_readers reading reference (s:=0) (u:=0) (by decide +kernel)
  exact (rooted_short_same_family _ _ cert).trans ref_family
end H02R006
namespace H02R007
def T : Table (Fin 44) := ⟨(fun i=>(#[0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,3,0,3,0,0])[i.val]!),(fun i=>(#[![2,2,2,1],![3,3,4,0],![0,0,0,3],![1,1,6,2],![6,10,1,5],![7,11,8,4],![4,12,3,7],![5,13,9,6],![9,22,5,9],![8,23,7,8],![12,4,12,11],![13,5,14,10],![10,6,10,13],![11,7,16,12],![16,24,11,15],![17,25,18,14],![14,26,13,17],![15,27,20,16],![20,34,15,19],![21,35,21,18],![18,39,17,21],![19,40,19,20],![23,8,24,23],![22,9,26,22],![26,14,22,25],![27,15,28,24],![24,16,23,27],![25,17,30,26],![30,36,25,29],![31,37,32,28],![28,41,27,31],![29,42,33,30],![33,32,29,33],![32,33,31,32],![39,18,36,35],![40,19,38,34],![41,28,34,37],![42,29,37,36],![43,43,35,38],![34,20,41,40],![35,21,43,39],![36,30,39,42],![37,31,42,41],![38,38,40,43]])[i.val]!)⟩
private def reading : Reader T M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,0,2,8,20,8,20,21,21,6,16,6,16,12,10,12,10,15,5,15,5,17,17,13,11,13,11,14,4,14,4,1,1,18,7,19,9,3,18,7,19,9,3])[i.val]!) : Fin 44 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
theorem valid : Valid true T := valid_of_reader reading canonical_valid (by decide +kernel)
theorem physical_family : groupFamily T 0 valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  obtain ⟨ps,cert⟩ := short_of_readers reading reference (s:=0) (u:=0) (by decide +kernel)
  exact (rooted_short_same_family _ _ cert).trans ref_family
end H02R007
namespace H03R000
def T : Table (Fin 44) := ⟨(fun i=>(#[0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,0,0,3,0,3])[i.val]!),(fun i=>(#[![0,2,2,1],![1,3,4,0],![2,0,0,3],![3,1,6,2],![4,10,1,5],![5,11,8,4],![6,12,3,7],![7,13,9,6],![8,22,5,9],![9,23,7,8],![10,4,12,11],![11,5,14,10],![12,6,10,13],![13,7,16,12],![14,24,11,15],![15,25,18,14],![16,26,13,17],![17,27,20,16],![18,34,15,19],![19,35,21,18],![20,43,17,21],![21,42,19,20],![22,8,24,23],![23,9,26,22],![24,14,22,25],![25,15,28,24],![26,16,23,27],![27,17,30,26],![28,36,25,29],![29,37,32,28],![30,41,27,31],![31,40,33,30],![32,33,29,33],![33,32,31,32],![34,18,36,35],![35,19,38,34],![36,28,34,37],![37,29,40,36],![38,39,35,39],![39,38,42,38],![40,31,37,41],![41,30,43,40],![42,21,39,43],![43,20,41,42]])[i.val]!)⟩
private def reading : Reader T M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,0,2,8,20,8,20,21,21,6,16,6,16,12,10,12,10,15,5,15,5,17,17,13,11,13,11,14,4,14,4,1,1,18,7,19,9,3,3,9,19,7,18])[i.val]!) : Fin 44 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
theorem valid : Valid true T := valid_of_reader reading canonical_valid (by decide +kernel)
theorem physical_family : groupFamily T 0 valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  obtain ⟨ps,cert⟩ := short_of_readers reading reference (s:=0) (u:=0) (by decide +kernel)
  exact (rooted_short_same_family _ _ cert).trans ref_family
end H03R000
namespace H03R001
def T : Table (Fin 44) := ⟨(fun i=>(#[0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,0,0,3,0,3])[i.val]!),(fun i=>(#[![0,2,2,1],![1,3,4,0],![2,0,0,3],![3,1,6,2],![4,10,1,5],![5,11,8,4],![6,12,3,7],![7,13,9,6],![8,22,5,9],![9,23,7,8],![10,4,12,11],![11,5,14,10],![12,6,10,13],![13,7,16,12],![14,24,11,15],![15,25,18,14],![16,26,13,17],![17,27,20,16],![18,34,15,19],![19,35,21,18],![20,43,17,21],![21,42,19,20],![22,8,24,23],![23,9,26,22],![24,14,22,25],![25,15,28,24],![26,16,23,27],![27,17,30,26],![28,36,25,29],![29,37,32,28],![30,41,27,31],![31,40,33,30],![32,33,29,33],![33,32,31,32],![43,18,36,35],![42,19,38,34],![41,28,34,37],![40,29,40,36],![39,39,35,39],![38,38,42,38],![37,31,37,41],![36,30,43,40],![35,21,39,43],![34,20,41,42]])[i.val]!)⟩
private def reading : Reader T M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,0,2,8,20,8,20,21,21,6,16,6,16,12,10,12,10,15,5,15,5,17,17,13,11,13,11,14,4,14,4,1,1,18,7,19,9,3,3,9,19,7,18])[i.val]!) : Fin 44 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
theorem valid : Valid true T := valid_of_reader reading canonical_valid (by decide +kernel)
theorem physical_family : groupFamily T 0 valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  obtain ⟨ps,cert⟩ := short_of_readers reading reference (s:=0) (u:=0) (by decide +kernel)
  exact (rooted_short_same_family _ _ cert).trans ref_family
end H03R001
namespace H03R002
def T : Table (Fin 44) := ⟨(fun i=>(#[0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,0,0,3,0,3])[i.val]!),(fun i=>(#[![0,2,2,1],![1,3,4,0],![2,0,0,3],![3,1,6,2],![4,10,1,5],![5,11,8,4],![6,12,3,7],![7,13,9,6],![8,22,5,9],![9,23,7,8],![12,4,12,11],![13,5,14,10],![10,6,10,13],![11,7,16,12],![16,24,11,15],![17,25,18,14],![14,26,13,17],![15,27,20,16],![20,34,15,19],![21,35,21,18],![18,43,17,21],![19,42,19,20],![23,8,24,23],![22,9,26,22],![26,14,22,25],![27,15,28,24],![24,16,23,27],![25,17,30,26],![30,36,25,29],![31,37,32,28],![28,41,27,31],![29,40,33,30],![33,33,29,33],![32,32,31,32],![34,18,36,35],![35,19,38,34],![36,28,34,37],![37,29,40,36],![38,39,35,39],![39,38,42,38],![40,31,37,41],![41,30,43,40],![42,21,39,43],![43,20,41,42]])[i.val]!)⟩
private def reading : Reader T M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,0,2,8,20,8,20,21,21,6,16,6,16,12,10,12,10,15,5,15,5,17,17,13,11,13,11,14,4,14,4,1,1,18,7,19,9,3,3,9,19,7,18])[i.val]!) : Fin 44 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
theorem valid : Valid true T := valid_of_reader reading canonical_valid (by decide +kernel)
theorem physical_family : groupFamily T 0 valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  obtain ⟨ps,cert⟩ := short_of_readers reading reference (s:=0) (u:=0) (by decide +kernel)
  exact (rooted_short_same_family _ _ cert).trans ref_family
end H03R002
namespace H03R003
def T : Table (Fin 44) := ⟨(fun i=>(#[0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,0,0,3,0,3])[i.val]!),(fun i=>(#[![0,2,2,1],![1,3,4,0],![2,0,0,3],![3,1,6,2],![4,10,1,5],![5,11,8,4],![6,12,3,7],![7,13,9,6],![8,22,5,9],![9,23,7,8],![12,4,12,11],![13,5,14,10],![10,6,10,13],![11,7,16,12],![16,24,11,15],![17,25,18,14],![14,26,13,17],![15,27,20,16],![20,34,15,19],![21,35,21,18],![18,43,17,21],![19,42,19,20],![23,8,24,23],![22,9,26,22],![26,14,22,25],![27,15,28,24],![24,16,23,27],![25,17,30,26],![30,36,25,29],![31,37,32,28],![28,41,27,31],![29,40,33,30],![33,33,29,33],![32,32,31,32],![43,18,36,35],![42,19,38,34],![41,28,34,37],![40,29,40,36],![39,39,35,39],![38,38,42,38],![37,31,37,41],![36,30,43,40],![35,21,39,43],![34,20,41,42]])[i.val]!)⟩
private def reading : Reader T M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,0,2,8,20,8,20,21,21,6,16,6,16,12,10,12,10,15,5,15,5,17,17,13,11,13,11,14,4,14,4,1,1,18,7,19,9,3,3,9,19,7,18])[i.val]!) : Fin 44 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
theorem valid : Valid true T := valid_of_reader reading canonical_valid (by decide +kernel)
theorem physical_family : groupFamily T 0 valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  obtain ⟨ps,cert⟩ := short_of_readers reading reference (s:=0) (u:=0) (by decide +kernel)
  exact (rooted_short_same_family _ _ cert).trans ref_family
end H03R003
namespace H03R004
def T : Table (Fin 44) := ⟨(fun i=>(#[0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,0,0,3,0,3])[i.val]!),(fun i=>(#[![2,2,2,1],![3,3,4,0],![0,0,0,3],![1,1,6,2],![6,10,1,5],![7,11,8,4],![4,12,3,7],![5,13,9,6],![9,22,5,9],![8,23,7,8],![10,4,12,11],![11,5,14,10],![12,6,10,13],![13,7,16,12],![14,24,11,15],![15,25,18,14],![16,26,13,17],![17,27,20,16],![18,34,15,19],![19,35,21,18],![20,43,17,21],![21,42,19,20],![22,8,24,23],![23,9,26,22],![24,14,22,25],![25,15,28,24],![26,16,23,27],![27,17,30,26],![28,36,25,29],![29,37,32,28],![30,41,27,31],![31,40,33,30],![32,33,29,33],![33,32,31,32],![34,18,36,35],![35,19,38,34],![36,28,34,37],![37,29,40,36],![38,39,35,39],![39,38,42,38],![40,31,37,41],![41,30,43,40],![42,21,39,43],![43,20,41,42]])[i.val]!)⟩
private def reading : Reader T M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,0,2,8,20,8,20,21,21,6,16,6,16,12,10,12,10,15,5,15,5,17,17,13,11,13,11,14,4,14,4,1,1,18,7,19,9,3,3,9,19,7,18])[i.val]!) : Fin 44 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
theorem valid : Valid true T := valid_of_reader reading canonical_valid (by decide +kernel)
theorem physical_family : groupFamily T 0 valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  obtain ⟨ps,cert⟩ := short_of_readers reading reference (s:=0) (u:=0) (by decide +kernel)
  exact (rooted_short_same_family _ _ cert).trans ref_family
end H03R004
namespace H03R005
def T : Table (Fin 44) := ⟨(fun i=>(#[0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,0,0,3,0,3])[i.val]!),(fun i=>(#[![2,2,2,1],![3,3,4,0],![0,0,0,3],![1,1,6,2],![6,10,1,5],![7,11,8,4],![4,12,3,7],![5,13,9,6],![9,22,5,9],![8,23,7,8],![10,4,12,11],![11,5,14,10],![12,6,10,13],![13,7,16,12],![14,24,11,15],![15,25,18,14],![16,26,13,17],![17,27,20,16],![18,34,15,19],![19,35,21,18],![20,43,17,21],![21,42,19,20],![22,8,24,23],![23,9,26,22],![24,14,22,25],![25,15,28,24],![26,16,23,27],![27,17,30,26],![28,36,25,29],![29,37,32,28],![30,41,27,31],![31,40,33,30],![32,33,29,33],![33,32,31,32],![43,18,36,35],![42,19,38,34],![41,28,34,37],![40,29,40,36],![39,39,35,39],![38,38,42,38],![37,31,37,41],![36,30,43,40],![35,21,39,43],![34,20,41,42]])[i.val]!)⟩
private def reading : Reader T M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,0,2,8,20,8,20,21,21,6,16,6,16,12,10,12,10,15,5,15,5,17,17,13,11,13,11,14,4,14,4,1,1,18,7,19,9,3,3,9,19,7,18])[i.val]!) : Fin 44 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
theorem valid : Valid true T := valid_of_reader reading canonical_valid (by decide +kernel)
theorem physical_family : groupFamily T 0 valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  obtain ⟨ps,cert⟩ := short_of_readers reading reference (s:=0) (u:=0) (by decide +kernel)
  exact (rooted_short_same_family _ _ cert).trans ref_family
end H03R005
namespace H03R006
def T : Table (Fin 44) := ⟨(fun i=>(#[0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,0,0,3,0,3])[i.val]!),(fun i=>(#[![2,2,2,1],![3,3,4,0],![0,0,0,3],![1,1,6,2],![6,10,1,5],![7,11,8,4],![4,12,3,7],![5,13,9,6],![9,22,5,9],![8,23,7,8],![12,4,12,11],![13,5,14,10],![10,6,10,13],![11,7,16,12],![16,24,11,15],![17,25,18,14],![14,26,13,17],![15,27,20,16],![20,34,15,19],![21,35,21,18],![18,43,17,21],![19,42,19,20],![23,8,24,23],![22,9,26,22],![26,14,22,25],![27,15,28,24],![24,16,23,27],![25,17,30,26],![30,36,25,29],![31,37,32,28],![28,41,27,31],![29,40,33,30],![33,33,29,33],![32,32,31,32],![34,18,36,35],![35,19,38,34],![36,28,34,37],![37,29,40,36],![38,39,35,39],![39,38,42,38],![40,31,37,41],![41,30,43,40],![42,21,39,43],![43,20,41,42]])[i.val]!)⟩
private def reading : Reader T M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,0,2,8,20,8,20,21,21,6,16,6,16,12,10,12,10,15,5,15,5,17,17,13,11,13,11,14,4,14,4,1,1,18,7,19,9,3,3,9,19,7,18])[i.val]!) : Fin 44 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
theorem valid : Valid true T := valid_of_reader reading canonical_valid (by decide +kernel)
theorem physical_family : groupFamily T 0 valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  obtain ⟨ps,cert⟩ := short_of_readers reading reference (s:=0) (u:=0) (by decide +kernel)
  exact (rooted_short_same_family _ _ cert).trans ref_family
end H03R006
namespace H03R007
def T : Table (Fin 44) := ⟨(fun i=>(#[0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,0,0,3,0,3])[i.val]!),(fun i=>(#[![2,2,2,1],![3,3,4,0],![0,0,0,3],![1,1,6,2],![6,10,1,5],![7,11,8,4],![4,12,3,7],![5,13,9,6],![9,22,5,9],![8,23,7,8],![12,4,12,11],![13,5,14,10],![10,6,10,13],![11,7,16,12],![16,24,11,15],![17,25,18,14],![14,26,13,17],![15,27,20,16],![20,34,15,19],![21,35,21,18],![18,43,17,21],![19,42,19,20],![23,8,24,23],![22,9,26,22],![26,14,22,25],![27,15,28,24],![24,16,23,27],![25,17,30,26],![30,36,25,29],![31,37,32,28],![28,41,27,31],![29,40,33,30],![33,33,29,33],![32,32,31,32],![43,18,36,35],![42,19,38,34],![41,28,34,37],![40,29,40,36],![39,39,35,39],![38,38,42,38],![37,31,37,41],![36,30,43,40],![35,21,39,43],![34,20,41,42]])[i.val]!)⟩
private def reading : Reader T M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,0,2,8,20,8,20,21,21,6,16,6,16,12,10,12,10,15,5,15,5,17,17,13,11,13,11,14,4,14,4,1,1,18,7,19,9,3,3,9,19,7,18])[i.val]!) : Fin 44 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
theorem valid : Valid true T := valid_of_reader reading canonical_valid (by decide +kernel)
theorem physical_family : groupFamily T 0 valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  obtain ⟨ps,cert⟩ := short_of_readers reading reference (s:=0) (u:=0) (by decide +kernel)
  exact (rooted_short_same_family _ _ cert).trans ref_family
end H03R007
namespace H04R000
def T : Table (Fin 66) := ⟨(fun i=>(#[0,0,0,3,3,0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,0,2,1,1,2,0,2,1,1,2,0,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,3,0,3,0,0,3,0,3,0,0])[i.val]!),(fun i=>(#[![0,5,0,1],![1,6,2,0],![2,15,1,3],![3,16,4,2],![4,33,3,4],![5,0,7,6],![6,1,9,5],![7,7,5,8],![8,8,11,7],![9,17,6,10],![10,18,13,9],![11,27,8,12],![12,28,14,11],![13,39,10,14],![14,40,12,13],![15,2,17,16],![16,3,19,15],![17,9,15,18],![18,10,21,17],![19,34,16,20],![20,35,23,19],![21,41,18,22],![22,42,25,21],![23,51,20,24],![24,52,26,23],![25,56,22,26],![26,57,24,25],![27,11,27,28],![28,12,29,27],![29,43,28,30],![30,44,31,29],![31,61,30,32],![32,62,32,31],![33,4,34,33],![34,19,33,35],![35,20,36,34],![36,53,35,37],![37,54,38,36],![38,38,37,38],![39,13,41,40],![40,14,43,39],![41,21,39,42],![42,22,45,41],![43,29,40,44],![44,30,47,43],![45,58,42,46],![46,59,49,45],![47,63,44,48],![48,64,50,47],![49,49,46,50],![50,50,48,49],![51,23,53,52],![52,24,55,51],![53,36,51,54],![54,37,54,53],![55,60,52,55],![56,25,58,57],![57,26,60,56],![58,45,56,59],![59,46,59,58],![60,55,57,60],![61,31,63,62],![62,32,65,61],![63,47,61,64],![64,48,64,63],![65,65,62,65]])[i.val]!)⟩
private def reading : Reader T M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,8,20,21,0,2,0,2,8,20,8,20,21,21,6,16,6,16,12,10,12,10,15,5,15,5,6,16,12,10,15,5,17,13,11,14,4,1,17,17,13,11,13,11,14,4,14,4,1,1,18,7,19,9,3,18,7,19,9,3,18,7,19,9,3])[i.val]!) : Fin 66 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
theorem valid : Valid true T := valid_of_reader reading canonical_valid (by decide +kernel)
theorem physical_family : groupFamily T 0 valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  obtain ⟨ps,cert⟩ := short_of_readers reading reference (s:=0) (u:=0) (by decide +kernel)
  exact (rooted_short_same_family _ _ cert).trans ref_family
end H04R000
namespace H04R001
def T : Table (Fin 66) := ⟨(fun i=>(#[0,0,0,3,3,0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,0,2,1,1,2,0,2,1,1,2,0,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,3,0,3,0,0,3,0,3,0,0])[i.val]!),(fun i=>(#[![0,5,0,1],![1,6,2,0],![2,15,1,3],![3,16,4,2],![4,33,3,4],![5,0,7,6],![6,1,9,5],![7,7,5,8],![8,8,11,7],![9,17,6,10],![10,18,13,9],![11,27,8,12],![12,28,14,11],![13,39,10,14],![14,40,12,13],![15,2,17,16],![16,3,19,15],![17,9,15,18],![18,10,21,17],![19,34,16,20],![20,35,23,19],![21,41,18,22],![22,42,25,21],![23,51,20,24],![24,52,26,23],![25,56,22,26],![26,57,24,25],![27,11,27,28],![28,12,29,27],![29,43,28,30],![30,44,31,29],![31,61,30,32],![32,62,32,31],![33,4,34,33],![34,19,33,35],![35,20,36,34],![36,53,35,37],![37,54,38,36],![38,38,37,38],![39,13,41,40],![40,14,43,39],![41,21,39,42],![42,22,45,41],![43,29,40,44],![44,30,47,43],![45,58,42,46],![46,59,49,45],![47,63,44,48],![48,64,50,47],![49,49,46,50],![50,50,48,49],![56,23,53,52],![57,24,55,51],![58,36,51,54],![59,37,54,53],![60,60,52,55],![51,25,58,57],![52,26,60,56],![53,45,56,59],![54,46,59,58],![55,55,57,60],![61,31,63,62],![62,32,65,61],![63,47,61,64],![64,48,64,63],![65,65,62,65]])[i.val]!)⟩
private def reading : Reader T M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,8,20,21,0,2,0,2,8,20,8,20,21,21,6,16,6,16,12,10,12,10,15,5,15,5,6,16,12,10,15,5,17,13,11,14,4,1,17,17,13,11,13,11,14,4,14,4,1,1,18,7,19,9,3,18,7,19,9,3,18,7,19,9,3])[i.val]!) : Fin 66 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
theorem valid : Valid true T := valid_of_reader reading canonical_valid (by decide +kernel)
theorem physical_family : groupFamily T 0 valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  obtain ⟨ps,cert⟩ := short_of_readers reading reference (s:=0) (u:=0) (by decide +kernel)
  exact (rooted_short_same_family _ _ cert).trans ref_family
end H04R001
namespace H04R002
def T : Table (Fin 66) := ⟨(fun i=>(#[0,0,0,3,3,0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,0,2,1,1,2,0,2,1,1,2,0,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,3,0,3,0,0,3,0,3,0,0])[i.val]!),(fun i=>(#[![0,5,0,1],![1,6,2,0],![2,15,1,3],![3,16,4,2],![4,33,3,4],![5,0,7,6],![6,1,9,5],![7,7,5,8],![8,8,11,7],![9,17,6,10],![10,18,13,9],![11,27,8,12],![12,28,14,11],![13,39,10,14],![14,40,12,13],![17,2,17,16],![18,3,19,15],![15,9,15,18],![16,10,21,17],![21,34,16,20],![22,35,23,19],![19,41,18,22],![20,42,25,21],![25,51,20,24],![26,52,26,23],![23,56,22,26],![24,57,24,25],![27,11,27,28],![28,12,29,27],![29,43,28,30],![30,44,31,29],![31,61,30,32],![32,62,32,31],![33,4,34,33],![34,19,33,35],![35,20,36,34],![36,53,35,37],![37,54,38,36],![38,38,37,38],![40,13,41,40],![39,14,43,39],![43,21,39,42],![44,22,45,41],![41,29,40,44],![42,30,47,43],![47,58,42,46],![48,59,49,45],![45,63,44,48],![46,64,50,47],![50,49,46,50],![49,50,48,49],![51,23,53,52],![52,24,55,51],![53,36,51,54],![54,37,54,53],![55,60,52,55],![56,25,58,57],![57,26,60,56],![58,45,56,59],![59,46,59,58],![60,55,57,60],![61,31,63,62],![62,32,65,61],![63,47,61,64],![64,48,64,63],![65,65,62,65]])[i.val]!)⟩
private def reading : Reader T M0.table (fun _=>false) M0.color where
  read := ((fun i=>(#[0,2,8,20,21,0,2,0,2,8,20,8,20,21,21,6,16,6,16,12,10,12,10,15,5,15,5,6,16,12,10,15,5,17,13,11,14,4,1,17,17,13,11,13,11,14,4,14,4,1,1,18,7,19,9,3,18,7,19,9,3,18,7,19,9,3])[i.val]!) : Fin 66 → Fin 22)
  obs := by decide +kernel
  step := by decide +kernel
theorem valid : Valid true T := valid_of_reader reading canonical_valid (by decide +kernel)
theorem physical_family : groupFamily T 0 valid (fun _=>false) = bodyFamily (bodiesAt 0) := by
  obtain ⟨ps,cert⟩ := short_of_readers reading reference (s:=0) (u:=0) (by decide +kernel)
  exact (rooted_short_same_family _ _ cert).trans ref_family
end H04R002
def families : Fin 20 → Set (Set Point) := ![groupFamily H00R000.T 0 H00R000.valid (fun _=>false),groupFamily H02R000.T 0 H02R000.valid (fun _=>false),groupFamily H02R001.T 0 H02R001.valid (fun _=>false),groupFamily H02R002.T 0 H02R002.valid (fun _=>false),groupFamily H02R003.T 0 H02R003.valid (fun _=>false),groupFamily H02R004.T 0 H02R004.valid (fun _=>false),groupFamily H02R005.T 0 H02R005.valid (fun _=>false),groupFamily H02R006.T 0 H02R006.valid (fun _=>false),groupFamily H02R007.T 0 H02R007.valid (fun _=>false),groupFamily H03R000.T 0 H03R000.valid (fun _=>false),groupFamily H03R001.T 0 H03R001.valid (fun _=>false),groupFamily H03R002.T 0 H03R002.valid (fun _=>false),groupFamily H03R003.T 0 H03R003.valid (fun _=>false),groupFamily H03R004.T 0 H03R004.valid (fun _=>false),groupFamily H03R005.T 0 H03R005.valid (fun _=>false),groupFamily H03R006.T 0 H03R006.valid (fun _=>false),groupFamily H03R007.T 0 H03R007.valid (fun _=>false),groupFamily H04R000.T 0 H04R000.valid (fun _=>false),groupFamily H04R001.T 0 H04R001.valid (fun _=>false),groupFamily H04R002.T 0 H04R002.valid (fun _=>false)]
theorem all_twenty_equal (i : Fin 20) : families i = bodyFamily (bodiesAt 0) := by
  fin_cases i
  · exact H00R000.physical_family
  · exact H02R000.physical_family
  · exact H02R001.physical_family
  · exact H02R002.physical_family
  · exact H02R003.physical_family
  · exact H02R004.physical_family
  · exact H02R005.physical_family
  · exact H02R006.physical_family
  · exact H02R007.physical_family
  · exact H03R000.physical_family
  · exact H03R001.physical_family
  · exact H03R002.physical_family
  · exact H03R003.physical_family
  · exact H03R004.physical_family
  · exact H03R005.physical_family
  · exact H03R006.physical_family
  · exact H03R007.physical_family
  · exact H04R000.physical_family
  · exact H04R001.physical_family
  · exact H04R002.physical_family
end
end SquareHex.MixedMoves.Marked.NativeWalls.E01.ZeroReaderRows
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.E01.ZeroReaderRows.all_twenty_equal
